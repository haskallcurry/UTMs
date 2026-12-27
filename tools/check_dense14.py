"""Reconstruct the packed programs and compare to real exported tapes.

Requires Python 3.9 or later with assertions enabled and a built tape14.
--long additionally serializes and runs the 207.5 MiB self-simulation.
"""

from argparse import ArgumentParser
from collections import deque
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory
import re

from check_binary14 import TABLE
from check_compact14 import Program
from check_poly14 import source
from check_reduce14 import compact, decision, image
from check_runner import EXE, cli, run as run_source, simulated
from check_solo14 import program
from run_compact14 import Fragment, Period, Writes, read_answer, read_bit


class Dense:
    """Lay out seven strips in reversed address order. Work in logical bits."""

    def __init__(self, p):
        self.p = p
        self.n = n = len(p.delta)
        self.k = k = (n-1).bit_length()
        self.address = [1 << i for i in reversed(range(k))]+[1]
        self.ctrl = [[j for j in range(8) if p.groups[j] == g] for g in range(8)]
        self.codes = codes = [tuple(self.code(x, g) for g in range(8)) for x in range(n)]
        self.planes, work, ink = [], [], 0
        for line in range(7):
            col = []
            for x in reversed(range(n)):
                strips = p.strips[1+p.delta[x]]
                if line in strips:
                    j = strips.index(line)
                    col.append(p.out[x][(7-j) % 4][j//4])
                else:
                    col.append(None)
            row = [bytes(codes[x][g][b] if x is not None else 0
                         for b in range(len(codes[0][g])) for x in col) for g in range(8)]
            self.planes.append(row)
            # Each 01 boundary requires a new stroke. Add a guard stroke per group.
            work.append(2+sum(a.count(b'\x00\x01')+2 for a in row))
            ink += sum(a.count(b'\x01') for a in row)

        self.work = work+[0]
        self.D = d = 2**k
        size = (2*k+18)*n+n-1+sum(work)
        self.F = f = 1 << (max((size+7)//8, (ink+d+9)//10, d)-1).bit_length()
        self.H = 4*f
        assert 16*self.H <= p.H
        self.extra = 8*f-size
        self.groups = []
        i = 294*f+self.extra+n-1
        for g in range(8):
            self.groups.append(i)
            i += len(self.codes[0][g])*n+n+self.work[g]
        assert i == 302*f
        early = max(d-ink, 0)
        late = 10*f-d-ink-early
        self.fill = [(early, 4*f-d-early)]+[(0, 0)]*6+[(late, 10*f-2*d-late)]
        assert all(min(pair) >= 0 for pair in self.fill)
        self.fixed = [self.fixed_score(g) for g in range(8)]

    def code(self, x, g):
        ans = []
        if g in (0, 7):
            bits = [(x >> i) & 1 for i in reversed(range(self.k))]+[0]
            ans = [int(g == 7) ^ b for b in bits]
        for j in self.ctrl[g]:
            ans.append(int(j < 4*(1+self.p.delta[x])))
        return ans

    def strokes(self, line):
        yield 0, self.extra
        for g, w in enumerate(self.planes[line]):
            for x in re.split(b'(?<=\x00)(?=\x01)', w):
                a = x.count(b'\x01')
                assert x == b'\1'*a+b'\0'*(len(x)-a)
                yield a, len(x)-a
            yield 0, self.n+self.work[g]
        yield 0, self.n-1

    def signals(self, g):
        if g in (0, 7):
            for a in self.address:
                yield a, 0
        for j in self.ctrl[g]:
            yield 2*self.F*self.p.weights[j], 2*self.F*int(j in [2, 4, 6, 7])

    def constants(self, g):
        yield self.fill[g]
        if g < 7:
            yield from self.strokes(g)

    def build(self):
        """Generate the nonempty runs at their physical queue positions."""
        for g in range(8):
            i = self.groups[g]
            for a, b in self.signals(g):
                if a:
                    yield 2*i, 2*a
                if b:
                    yield 2*i+1, b
                i += self.n
            for a, b in self.constants(g):
                if a:
                    yield 2*i, 2*a
                if b:
                    yield 2*i+1, b
                i += 1
            if g < 7:
                assert i+self.n-1 == self.groups[g+1]

    def packet(self, x):
        p = bytearray(b'\xaa'*(156*self.H//8))
        for g, code in enumerate(self.codes[x]):
            k = self.groups[g]
            for b in code:
                p[k//4] |= b << (2*(k % 4))
                k += self.n
        return p

    def fixed_score(self, g):
        w = Writes()
        for a, b in self.constants(g):
            w.add_run(0, 2*a)
            w.add_run(1, b)
        return w

    def score(self, x):
        w = Writes()
        for g in range(8):
            for bit, (a, b) in zip(self.codes[x][g], self.signals(g)):
                w.add_run(bit, 2*a)
                w.add_run(1, b)
            w.append(self.fixed[g])
        assert w.zeros+w.ones == (4+self.p.delta[x])*39*self.H
        return w

    def test(self, sample):
        """Expand the actual queue strings at all four possible alignments."""
        raw = list(self.build())
        assert all(t[0] < u[0] for t, u in zip(raw, raw[1:]))
        stride = 156*self.H
        assert sum(k for i, k in raw)+stride == self.F*1024
        for x in sample:
            p = self.packet(x)
            w = b''.join((b'\x00\x01' if (p[i//8] >> (i % 8)) & 1 else b'\x01')*k
                         for i, k in raw)
            assert len(w) == stride+39*self.H*self.p.delta[x]
            for q in range(4):
                v = b'\x00\x01'*(q*39*self.H//2)+w
                n, rem = divmod(len(v), stride)
                assert rem == 39*self.H*((q+self.p.delta[x]) % 4)
                assert len(self.p.out[x][q]) == n
                for j, y in enumerate(self.p.out[x][q]):
                    u = v[j*stride:(j+1)*stride]
                    z = self.packet(y)
                    assert u[1::2].count(b'\x01') == stride//2
                    assert all(u[i] == ((z[i//8] >> (i % 8)) & 1) for i, _ in raw)

    def measure(self, data, q, offset, limit):
        """Execute all packet operations, accumulating exact head motion."""
        cells = (len(data)*156+39*q)*self.H
        zeros = cells//2-sum(sum(map(sum, self.codes[x])) for x in data)
        writes, scores = Writes(), {}
        todo = deque(data)
        for k in range(limit+1):
            if not todo:
                assert q == 3
                return k, writes.head_moves(256*self.H, offset+2, cells, zeros)
            if k == limit:
                return None
            x = todo.popleft()
            todo.extend(self.p.out[x][q])
            q = (q+self.p.delta[x]) % 4
            if x not in scores:
                scores[x] = self.score(x)
            writes.append(scores[x])


def check_fragments(rng):
    for ops in ([(0, 29)], [(0, 5), (1, 13), (3, 5), (9, 4)], [(1, 9717)]):
        for mask in (0, 1, 2, 0xffff, rng.randrange(1024)):
            word = Fragment(ops, mask)
            bits = ''.join(('01' if mask >> i & 1 else '1')*k for i, k in ops)
            assert word.length == len(bits)
            for _ in range(160):
                i = rng.randrange(len(bits))
                n = rng.randint(1, min(len(bits)-i, 121))
                assert word.read(i, n) == int(bits[i:i+n][::-1], 2)


def check_periods(rng):
    """Compare arbitrary physical inputs with literal cyclic bit operations."""
    valid = rejected = 0
    for _ in range(200):
        size = 8*rng.randrange(4, 25)
        start = rng.randrange(3*size//4, size)
        lengths = [0]*size
        for _ in range(rng.randrange(1, 10)):
            lengths[rng.randrange(start, size)] += rng.randrange(1, 1+size//9)
        raw = ''.join('0'*k+'1' for k in lengths)
        p = Period(raw)
        data = bytes(rng.randrange(256) for _ in range(size//8*rng.randint(1, 6)))
        todo = deque(int(b) for a in data for b in f'{a:08b}'[::-1])
        gap = rng.randrange(2, 41)
        w = Writes()
        for k in range(60):
            if len(todo) % size >= p.first:
                try:
                    p.run(gap, data, k)
                except AssertionError as e:
                    assert 'reaches a nonempty run' in str(e)
                    rejected += 1
                    break
                raise AssertionError('unsafe partial packet accepted')
            if len(todo) < size:
                final = gap+k*size+len(todo)+1
                events = len(raw)*k+len(todo)+1
                zeros = sum(f'{a:08b}'.count('0') for a in data)
                moves = w.head_moves(len(raw), gap, len(data)*8, zeros)
                assert p.run(gap, data, k-1) is None
                assert p.run(gap, data, k, True) == (k, events, final, moves)
                valid += 1
                break
            for n in lengths:
                bit = todo.popleft()
                todo.extend(([0, 1] if bit else [1])*n)
                w.add_run(bit, n)
        else:
            assert p.run(gap, data, 59) is None
    assert valid > 0 and rejected > 0
    print(f'{valid} complete bit queues verified and {rejected} unsafe partial packets rejected')


def test(mode, code, tape, path=None, limit=4, budget=500000):
    rows = code.split('_')
    table = source(rows)
    left, _, right = tape.partition('@') if '@' in tape else ('', '', tape)
    bit = int(right[0]) if right else 0
    stacks = [list(map(int, left[::-1])), list(map(int, right[1:]))]
    if mode == '--solo':
        p, colors, labels = program(len(rows), table, stacks, bit)
        data = [colors[x] for x in labels]
        q, before = 0, 5200*len(rows)+3
    else:
        build = decision if mode == '--poly' else compact
        p, colors, data, q, _, before = build(len(rows), table, stacks, bit)
    dense = Dense(p)
    h = dense.H
    offset = 0
    if mode == '--compact':
        s = len(data)//4
        offset = s if s < h else 27*s*156*h
    args = (mode, code, tape, '--dense')
    cells = (512+156*len(data)+39*q)*h+offset+5
    pad = -cells % 8
    unit = 'bit' if pad == 1 else 'bits'
    assert cli(*args) == [f'{before} original packet labels, {len(p.delta)} retained classes',
                          f'{512*h} program cells, {cells} cells including the trailing blank',
                          f'{(cells+7)//8} bytes, {pad} padding {unit}']
    print(f'{mode} {tape}, {len(colors)} reachable labels in {len(p.delta)} classes, '
          f'program {p.H//h} times shorter')
    rules = {chr(65+i): (row[:3], row[3:]) for i, row in enumerate(rows)}
    direct = run_source(rules, 'A', left+right, len(left), limit)
    if direct is None:
        assert cli(*args, '--run', limit) == [f'Still running after {simulated(limit)}.']
        assert dense.measure(data, q, offset, 20000) is None
        assert cli(*args, '--packets', 20000, '--moves')[0].startswith('Packet limit reached')
        return
    t, head, occupied = direct
    k, moves = dense.measure(data, q, offset, budget)
    events, final = (256*k+117)*h+1, offset+(156*k+117)*h+3
    if mode == '--compact':
        answer = sum(1 << (i-head) for i in occupied if i >= head)
        assert k == (102*8**t-27)*s+answer
        assert read_answer(final) == answer
        result = f'Answer  {answer}'
    else:
        bit = int(head in occupied)
        assert read_bit(final) == bit
        result = f'Final scanned bit  {bit}'
    readings = [f'Target D0 events  {events}', f'Target final gap  {final}', result]
    if t:
        assert cli(*args, '--run', t-1) == [f'Still running after {simulated(t-1)}.']
    assert cli(*args, '--run', t) == [f'Halt after {simulated(t)}']+readings
    assert cli(*args, '--packets', k-1)[0].startswith('Packet limit reached')
    report = [f'Halt after {k} packet operations and cleanup']+readings
    assert cli(*args, '--packets', k) == report
    assert cli(*args, '--packets', k+7, '--moves') == report+[f'Target head moves  {moves}']
    if path:
        image(path, args, dense, data, q, offset, cells, (k, events, final, moves))
    return k, moves


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--long', action='store_true', help='include the self-simulation file')
    opts = parser.parse_args()
    rng = Random(3214)
    check_fragments(rng)
    check_periods(rng)
    tests = 0
    for n in list(range(1, 21))+[24, 31, 32, 33, 49, 65, 136, 250, 491, 513]:
        delta = [rng.randrange(-1, 2) for _ in range(n)]
        out = [[[rng.randrange(n) for _ in range((q+4+d)//4)] for q in range(4)] for d in delta]
        a = Dense(Program(delta, out))
        sample = range(n) if n < 40 else [0, n//2, n-1]
        a.test(sample)
        tests += 4*len(sample)
    print(f'{tests} physical packet positions verified')
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/'dense.bin'
        for mode in ('--compact', '--poly', '--solo'):
            test(mode, '------', '1', path)
            test(mode, '---1LA', '1', path)
            test(mode, '1RA---', '1@01', path)
            test(mode, '1RA1RA', '0')
            test(mode, '0LB1LB_1LC1LC_0RD1RD_------', '011')
            for tail in [('--run', '-1'), ('--export', path, 'x'), ('--packets', 'xx'),
                         ('--observe', '1'), ('--reduce',), ('--packets', '100', '--run')]:
                assert run([EXE, mode, '------', '1', '--dense', *tail],
                           capture_output=True).returncode and not path.exists()
        for i in [12, 13, 14, 80, 200]:
            args = ('--compact', '------', '1'*i, '--dense')
            assert cli(*args, '--packets', 1000)[0].startswith('Packet limit reached')
            report = cli(*args, '--run', 0)
            assert read_answer(int(report[2].split()[-1])) == (1 << i)-1
        if opts.long:
            states = ['L']+[x for x in TABLE if x != 'L']
            names = {state: chr(65+i) for i, state in enumerate(states)}
            rows = [''.join('---' if a == 'halt' else a[:2]+names[a[2]] for a in TABLE[q])
                    for q in states]
            result = test('--solo', '_'.join(rows), '111010110110011', path, 640, 13539169)
            assert result == (13539169, 8616740408086220773694374544947)


if __name__ == '__main__':
    main()

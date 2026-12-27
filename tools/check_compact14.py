"""Cross-check the compact compiler on entire binary images.

Build tape14 first. Requires Python 3.9 or later and enabled assertions.
Regenerates the program using a four-column table of packet outputs,
checks every packed cell and executes the recovered cyclic bit program.
Run in a temporary directory, or pass --file for the one-step example.
"""
from argparse import ArgumentParser
from itertools import zip_longest
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from check_output import DUMMY, STOP, children, source_trace, width
from check_runner import EXE, cli, simulated
from run_compact14 import Period, commands, load_data, read_answer, runs


def alphabet(n):
    yield DUMMY
    yield STOP
    for q in range(n):
        for role in ['begin', 'L', 'R', 'end']:
            for stage, bit in [('main', 0), ('main', 1), ('broadcast', 0), ('reset', 0), ('reset', 1)]:
                yield stage, q, bit, role


def controller(n, table):
    """Output tuples indexed by the incoming counter q = 0,1,2,3."""
    letters = list(alphabet(n))
    ids = {x: 5+21*i for i, x in enumerate(letters)}
    delta = [-1, 0, 0, 0, 0]
    out = [[(), (0,), (0,), (0,)]] + [[(i,)]*4 for i in range(4)]
    for x in letters:
        stage, state, bit, role = x
        unused = x == STOP or (stage == 'main' and (state, bit) not in table)
        wide = not unused and width(table, x)
        mark = stage == 'broadcast' and role == 'R'
        a, b = [], []
        for phase in (0, 1):
            l, r = (DUMMY, DUMMY) if unused else children(table, x, phase)
            a.append([ids[l]+j for j in [4*mark, 1, 2, 3]])
            b.append([ids[r]+j for j in ([5, 5, 7, 6, 6] if phase and wide else range(4))])
        c = [ids[x]+i for i in range(21)]
        for m in (0, 2):
            if x == STOP:
                delta.append(0)
                out.append([(4,), (3,), (3,), (3,)])
            else:
                delta.append(1)
                out.append([(c[8],), (m,), (c[8],), (m, 0)])
            if m == 0:
                delta += [1, 1, 1]
                out += [
                    [(0,), (c[9],), (0,), (c[9], c[8])],
                    [(c[10],), (0,), (c[8],), (0, 0)],
                    [(0,), (c[10],), (0,), (c[10], c[10])],
                ]
        delta += [-1, -1, 0, 0, 0, 0] + [1]*9 + [1 if wide else -1]
        out += [
            [(), (c[11],), (c[11],), (c[11],)],
            [(), (c[12],), (c[12],), (c[12],)],
            [(c[12],), (c[8],), (c[11],), (c[8],)],
            [(c[13],), (c[10],), (c[13],), (c[10],)],
            [(c[7],), (c[17],), (c[7],), (c[17],)],
            [(c[14],), (a[0][1],), (c[14],), (a[1][1],)],
            [(c[13],), (c[7],), (c[13],), (c[7], c[13])],
            [(c[14],), (c[14],), (c[13],), (c[14], c[14])],
            [(c[15],), (c[9],), (c[15],), (c[9], c[15])],
            [(c[16],), (c[16],), (c[15],), (c[16], c[16])],
            [(c[17],), (c[18],), (c[17],), (c[18], c[18])],
            [(c[19],), (c[20],), (c[18],), (c[19], c[20])],
            [(a[0][0],), (a[0][2],), (a[1][0],), tuple(a[1][2:])],
            [(b[1][0],), (b[1][1],), (a[0][3],), tuple(b[0][:2])],
            [(b[0][2],), (b[0][2],), (b[1][2],), (b[0][2], b[0][2])],
            [((b[0][3],) if wide else ()), (b[0][3],), (b[0][3],), tuple(b[1][3:])],
        ]
    assert len(out) == len(delta) == 47+420*n
    for x, row in enumerate(out):
        assert all(len(ys) == (4+q+delta[x])//4 for q, ys in enumerate(row))
    return ids, delta, out


class Program:
    """Generate the nonzero A runs from a counter table."""
    strips = [[1, 4, 6], [0, 2, 4, 6], [0, 2, 3, 5, 6]]
    weights = [14, 10, 5, 10, 7, 3, 12, 17]
    groups = [0, 1, 2, 3, 3, 4, 5, 6]

    def __init__(self, delta, out):
        self.delta, self.out = delta, out
        self.k = k = max(3, (len(delta)-1).bit_length())
        self.S = 1 << (2*k+10).bit_length()
        self.R = 32*self.S
        self.r = 1 << k
        self.H = self.r*self.R
        self.h = self.H//2
        self.base = 149*self.h
        self.columns = [0]*(k+1) + self.groups + [7]*(k+2)
        self.rows = [g*(self.r//8) for g in self.columns]
        self.address = [self.R << i for i in reversed(range(k))] + [self.R]
        self.codes = [self.code(x) for x in range(len(delta))]

    def code(self, x):
        a = [(x >> i) & 1 for i in reversed(range(self.k))] + [0]
        ctrl = [int(i < 4*(1+self.delta[x])) for i in range(8)]
        return a + ctrl + [0] + [1-b for b in a] + [0]*(self.S-len(self.columns))

    def tile(self, strip, i):
        for z, row in enumerate(self.rows):
            x = max(0, self.r+row-i)
            if x >= len(self.out):
                yield 0
                continue
            slots = self.strips[1+self.delta[x]]
            j = slots.index(strip) if strip in slots else 0
            y = self.out[x][3-(j%4)][j//4]
            yield self.codes[y][z]
        yield from [0]*(self.S-len(self.rows))

    def build(self):
        R, S, h, k, B = self.R, self.S, self.h, self.k, self.base
        for i, w in enumerate(self.address):
            yield 2*(B+2*i), 2*w
        for j, weight in enumerate(self.weights):
            i = j+k+1
            base = B+self.rows[i]*R
            yield 2*(base+2*i), 2*weight*h
            if j in [2, 4, 6, 7]:
                yield 2*(base+2*i)+1, h
            if j == 3:
                continue
            strip = self.groups[j]
            for t in range(2*self.r):
                start = base + (t//16)*R + 8*S + (t%16)*(S+2)
                pending = 0
                for z, b in enumerate(self.tile(strip, t)):
                    if pending+1-b:
                        yield 2*(start+z)+1, pending+1-b
                    yield 2*(start+z+1), 2
                    pending = b
                if pending:
                    yield 2*(start+S)+1, pending
                fill = (3 if strip < 3 else 2)*S
                yield 2*(start+S+1), 2*fill
                yield 2*(start+S+1)+1, R-2*S-fill
        base = B+7*(self.r//8)*R
        yield 2*(base+2*(k+9))+1, h
        for z, w in enumerate(self.address):
            yield 2*(base+2*(z+k+10)), 2*w

    def packet(self, x):
        # Each pair of complementary signals uses a four-bit nibble.
        flags = sum((11 if b else 14) << (4*i) for i, b in enumerate(self.codes[x]))
        row = flags.to_bytes(self.S//2, 'little') + b'\xaa'*(self.R//4-self.S//2)
        return b'\xaa'*(self.base//4) + row*self.r + b'\xaa'*(5*self.h//4)

    def test_table(self):
        """For small tables, expand the actual physical output on every address."""
        prog = list(self.build())
        assert 156*self.H + sum(k for _, k in prog) == 256*self.H
        stride = 156*self.H
        for x, d in enumerate(self.delta):
            a = self.packet(x)
            taps = range(2*self.base, 2*self.base+4*self.k, 4)
            assert int(''.join(str(a[i//8] >> (i%8) & 1) for i in taps), 2) == x
            w = b''.join((b'\x00\x01' if a[i//8] >> (i%8) & 1 else b'\x01')*k
                         for i, k in prog)
            assert len(w) == stride + 39*self.H*d
            for q in range(4):
                v = b'\x00\x01'*(q*39*self.h) + w
                n, rem = divmod(len(v), stride)
                assert rem == (q+d)%4*39*self.H
                assert len(self.out[x][q]) == n
                for j, y in enumerate(self.out[x][q]):
                    u = v[j*stride:(j+1)*stride]
                    # Recover the packet label from the right-hand cells alone.
                    assert int(''.join(str(u[i]) for i in taps), 2) == y
                    b = self.packet(y)
                    assert u[1::2] == b'\x01'*(stride//2)
                    assert all(u[i] == b[i//8] >> (i%8) & 1 for i, _ in prog)
        return len(self.delta)*4


def test_small():
    rng = Random(142)
    count = 0
    for n in list(range(1, 10))+[13, 16, 17, 31, 32]:
        for seed in range(3):
            delta = [(x+seed)%3-1 for x in range(n)]
            out = [[tuple(rng.randrange(n) for _ in range((q+4+d)//4))
                    for q in range(4)] for d in delta]
            count += Program(delta, out).test_table()
    print(f'{count} physical counter cases passed')


def check_image(path, source, tape, left, bit, right):
    table = {}
    rows = source.split('_')
    for q, row in enumerate(rows):
        for b in range(2):
            w, move, dest = row[3*b:3*b+3]
            if w != '-':
                table[q, b] = int(w), move, ord(dest)-ord('A')
    ids, delta, out = controller(len(rows), table)
    p = Program(delta, out)
    labels = ['begin'] + ['L']*left + ['R']*right + ['end']
    xs = [('broadcast', 0, 0, kind) for kind in labels]
    s = 1 << (len(xs)-1).bit_length()
    xs.extend([DUMMY]*(s-len(xs)))
    with path.open('rb') as f:
        raw = commands(f)
        assert len(raw) == 256*p.H and raw.count('1') == 156*p.H
        for actual, expected in zip_longest(runs(raw), p.build()):
            assert actual == expected, (actual, expected)
        cycle = Period(raw)
        del raw
        gap, data = load_data(f)
    assert gap == (s if s < p.H else 27*s*156*p.H)+2
    i = 0
    for x in xs:
        for j in range(4):
            expected = p.packet(ids[x]+j)
            assert data[i:i+len(expected)] == expected
            i += len(expected)
    assert data[i:] == b'\xaa'*(bit*78*p.H//8)
    print(f'{source} {tape} verified all {path.stat().st_size} bytes')
    trace = source_trace(table, left, bit, right, 4)
    t = len(trace)-1
    answer = trace[-1][2] + 2*trace[-1][3]
    periods = 102*s*8**t + answer - 27*s
    assert cycle.run(gap, data, periods-1) is None
    k, events, final, moves = cycle.run(gap, data, periods, moves=True)
    assert k == periods and read_answer(final) == answer
    assert events == (256*k+117)*p.H+1 and final == gap+(4*k+3)*39*p.H+1
    expected = [f'Halt after {simulated(t)}', f'Target D0 events  {events}',
                f'Target final gap  {final}', f'Answer  {answer}']
    assert cli('--compact', source, tape, '--run', t) == expected
    assert cli('--compact', source, tape, '--moves', t) == expected + [f'Target head moves  {moves}']
    assert cli('--read-compact', final) == [str(answer)]
    print(f'{periods} full periods, {events} D0 events, gap {final}, answer {answer}, {moves} moves')


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--file', type=Path, help='check an existing ---1LA input for 1')
    parser.add_argument('--more', action='store_true', help='also test blank, left and right stacks')
    args = parser.parse_args()
    test_small()
    cases = [('---1LA', '1', 0, 1, 0)]
    if args.more:
        cases += [('------', '0', 0, 0, 0), ('1RA---', '1@01', 1, 0, 1)]
    with TemporaryDirectory() as tmp:
        for index, (source, tape, *stacks) in enumerate(cases):
            if index == 0 and args.file:
                check_image(args.file, source, tape, *stacks)
                continue
            path = Path(tmp)/'tape.bin'
            opts = ('--compact', source, tape, '--export', path)
            small = run([EXE, *opts, '1'], capture_output=True)
            assert small.returncode and not path.exists()
            cli(*opts)
            assert run([EXE, *opts], capture_output=True).returncode
            check_image(path, source, tape, *stacks)
            path.unlink()


if __name__ == '__main__':
    main()

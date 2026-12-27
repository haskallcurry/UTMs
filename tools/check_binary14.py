"""Finite cross-checks for docs/Binary14.md using only Python's standard library.

The example and short cyclic programs execute the binary transition table.
The remaining tests check the layers of the compiler separately, since the
general compilation produces tapes that are too large to run cell by cell.
Run with assertions enabled.
"""

from collections import deque
from itertools import product
from pathlib import Path
from random import Random
import json
import re


ROOT = Path(__file__).resolve().parents[1]


def read_table(path):
    text = path.read_text()
    if path.name == 'README.md':
        text = text.split('## A fourteen-state, two-symbol universal Turing machine\n', 1)[1]
        text = text.split('\n## ', 1)[0]
    rows = re.findall(r'^\| ([A-Z]) \| (halt|[01][LR][A-Z]) \| ([01][LR][A-Z]) \|$',
                      text, re.M)
    assert len(rows) == 14, path
    return {q: (z, o) for q, z, o in rows}


def check_sources():
    # Compare both Markdown copies and the offline viewer with the Lean source.
    assert TABLE == read_table(ROOT / 'README.md')
    viewer = (ROOT / 'tools/explore_binary14.html').read_text()
    rules = json.loads(viewer.split('const rules = ', 1)[1].split(';', 1)[0])
    assert TABLE == {q: tuple(row) for q, row in rules.items()}
    assert re.findall(r'<option>(0L[A-Z])</option>', viewer) == ['0LC', '0LL', '0LM']
    source = (ROOT / 'UTMs/Binary14/Machine.lean').read_text()
    rules = re.findall(r'^  \| ([A-Z]), (true|false) => (none|(?:left|right) (?:true|false) [A-Z])$',
                       source, re.M)
    assert len(rules) == 28 and len({(q, b) for q, b, _ in rules}) == 28
    for q, b, instruction in rules:
        action = 'halt'
        if instruction != 'none':
            direction, bit, state = instruction.split()
            action = str(int(bit == 'true')) + direction[0].upper() + state
        assert TABLE[q][b == 'true'] == action, (q, b, action)


TABLE = read_table(ROOT / 'docs/Binary14.md')


def pack(s):
    if len(s) == 1:
        return s
    left, right = s[:len(s)//2], s[len(s)//2:]
    return pack(''.join(str(int(x != y)) for x, y in zip(left, right))) + pack(right)


def integrate(s):
    y = 0
    out = []
    for b in s:
        y ^= int(b)
        out.append(str(y))
    return '0' + ''.join(out)


def tape(program, gap, data):
    pairs = ''.join('1' + x for x in program)
    s = pairs + '0' + '1'*gap + '0' + data
    return {p for p, b in enumerate(s, -len(pairs)) if b == '1'}


def sweep(t, x=0, after_pop=None, trace=None):
    """Return elapsed transitions and, on halt, the observed run length."""
    q = 'L'
    events = 0
    for steps in range(50 * (len(t) + 10)):
        if q == 'D' and x not in t:
            events += 1
            if trace is not None:
                trace.append(steps + 1)
            if after_pop is not None:
                # The next head position is x+1, on the bit being removed.
                assert {i-x-2 for i in t if i >= x+2} == {
                    i for i, b in enumerate(after_pop) if b == '1'
                }
        a = TABLE[q][x in t]
        if a == 'halt':
            assert events == 1
            assert q == 'C' and x not in t and x - 1 not in t
            length = 0
            while x - 2 - length in t:
                length += 1
            return steps, length
        b, d, q = a
        (t.add if b == '1' else t.discard)(x)
        x += 1 if d == 'R' else -1
        if q == 'L' and x == 0:
            assert events == 1
            return steps + 1, None
    raise AssertionError('sweep timed out')


def table_case(runs, data, rounds=16):
    cmds = ''.join('0'*k + '1' for k in runs)
    prog, gap, j, steps = pack(cmds), 2, 0, 0
    state = tape(prog, gap, data)
    for i in range(rounds):
        k = runs[i % len(runs)]
        if not data and k:
            return None  # The compiler excludes this case.
        expected = data[1:] + (('1' if data[0] == '0' else '01') * k) if data else None
        for op in '0'*k+'1':
            prog = integrate(prog)
            assert op == cmds[j % len(cmds)] == prog[-1]
            j += 1
            dt, result = sweep(state, after_pop=expected if op == '1' else None)
            steps += dt
            if not data:
                assert result == gap + 1 and op == '1'
                return steps, True
            assert result is None
            if op == '1':
                gap += 1
                data = data[1:]
            else:
                data += '1' if data[0] == '0' else '01'
            assert state == tape(prog, gap, data)
        assert data == expected
    return steps, False


def check_example():
    word = '1010111010101011011010'
    assert word in (ROOT / 'README.md').read_text()
    prog = pack('01011111')
    data, gap = '1', 2
    state = {i for i, b in enumerate(word, -2*len(prog)) if b == '1'}
    assert state == tape(prog, gap, data)
    steps = 0
    times = []
    for j, data in enumerate(['101', '01', '011', '11', '1', '', None]):
        event = []
        elapsed, result = sweep(state, -2*len(prog) if j == 0 else 0,
                                after_pop=data if j not in (0, 2) else None, trace=event)
        times.append(steps + event[0])
        steps += elapsed
        if data is None:
            assert result == gap + 1 == 7
        else:
            assert result is None
            prog = integrate(prog)
            gap += int(prog[-1])
            assert state == tape(prog, gap, data)
    assert steps == 429
    guide = (ROOT / 'docs/Binary14Trace.md').read_text()
    assert times == [int(n) for n in re.findall(r'^\| \d+ \| (\d+) \|', guide, re.M)]
    print(f'Example   {steps} transitions from the leftmost 1 to the halt')


def check_coverage():
    word = '111010110110011'
    assert word in (ROOT / 'README.md').read_text()
    assert ''.join('1' + b for b in pack('0111')) + '0110011' == word
    visits = re.findall(r'^    \| ([A-Z]) => \((\d+), (\d+)\)$',
                        (ROOT / 'UTMs/Binary14/Coverage.lean').read_text(), re.M)
    expected = {int(n): (q, b) for q, z, o in visits for b, n in enumerate((z, o))}
    assert set(expected.values()) == set(product(TABLE, (0, 1)))
    baseline = []
    for dest in 'CLM':
        t = {i for i, b in enumerate(word) if b == '1'}
        q, x = 'L', 0
        events = []
        for i in range(641):
            if dest == 'C':
                baseline.append((x, t.copy()))
            else:
                assert (x, t) == baseline[i]
            b = int(x in t)
            if i in expected:
                assert (q, b) == expected[i]
            instruction = '0L' + dest if (q, b) == ('F', 1) else TABLE[q][b]
            assert (instruction == 'halt') == (i == 640)
            if i == 640:
                break
            if (q, b) == ('D', 0):
                events.append(i+1)
            write, direction, q = instruction
            (t.add if write == '1' else t.discard)(x)
            x += 1 if direction == 'R' else -1
        assert events == [24, 66, 107, 152, 208, 269, 330, 399, 475, 556, 639]
    print('Coverage  all 28 entries and 640 transitions on each of three tables')


def check_table():
    assert len(TABLE) == 14 and sum(a == 'halt' for row in TABLE.values() for a in row) == 1
    cases = halts = steps = 0
    for m in range(1, 5):
        for runs in product(range(4), repeat=m):
            size = sum(runs) + m
            if size & (size-1):
                continue
            for n in range(5):
                for bs in product('01', repeat=n):
                    result = table_case(runs, ''.join(bs).replace('0', '01'))
                    if result is not None:
                        cases += 1
                        steps += result[0]
                        halts += result[1]
    print(f'Table     {cases} cases, {halts} halts, {steps} transitions')


def expand(w):
    return w.replace('1', '11')


def check_words():
    cases = 0
    H = 32
    for n in range(10):
        for bs in product('01', repeat=n):
            w = ''.join(bs)
            runs = [0]*H
            for i, b in enumerate(w):
                runs[H-2*len(w)+2*i+int(b)] = H
            assert runs[0] == 0 and sum(runs) == H*len(w)
            blocks = {'0': '1'*H, '1': '01'*(H//2)}
            for x in '01':
                out = ''.join(('1' if b == '0' else '01') * k
                              for b, k in zip(blocks[x], runs))
                expected = expand(w) if x == '1' else '11'*len(w)
                assert out == ''.join(blocks[b] for b in expected)
                cases += 1
    print(f'Words     {cases} bit and instruction pairs')


LENGTHS = (7, 7, 12, 7, 3, 6, 7, 7, 7, 7, 12, 7, 3, 6, 7, 7, 5)


class Counter:
    """Compile and exercise a whole packet table at the word level."""

    def __init__(self, acts, seed):
        self.acts = acts
        r = self.r = len(acts)
        assert r & (r - 1) == 0
        J = self.J = 1 << (2*r + 33).bit_length()
        g = r*J
        h = self.h = 16*g
        self.d, self.p = 8*h, 144*h
        self.sites = [140*h+16*i for i in range(2*r+33)]
        self.key = {self.code(x): x for x in range(r)}
        self.rows = []
        rng = Random(seed)
        lookup = {}
        for x, a in enumerate(acts):
            for q in range(18):
                c = 1 + (q + a)//18
                ys = [rng.randrange(r) for _ in range(c)]
                self.rows.append((x, q, ys))
                # Lay out the fixed words in raw coordinates.
                start = q*self.d + h + 16*J*x
                for j, width in enumerate(LENGTHS):
                    end = start + width*h
                    for t, y in enumerate(ys):
                        for i, b in enumerate(self.code(y)):
                            pos = t*self.p + self.sites[i]
                            if start <= pos < end:
                                assert (pos-start) % 16 == 0
                                slot = (j, (pos-start)//16)
                                assert slot not in lookup
                                lookup[slot] = b
                    start = end + h*(1 + int(j < 8*(a+1)))
                assert end + 2*h - 16*J*x == (q+18+a)*self.d
        assert len(lookup) == len(self.sites) * sum(len(y) for _, _, y in self.rows)
        fixed = []
        for j, width in enumerate(LENGTHS):
            m = 4 if j in (0, 1, 4) else 3
            tiles = ['0'*(16-2*m)+'1'*m, '1'*m+'0'*(16-2*m)]
            fixed.append(''.join(tiles[int(lookup.get((j, k), '0'))]
                                 for k in range(width*g)))
        addr = ['0'*(16*J)]*r
        middle = []
        for w in fixed[:-1]:
            middle.extend([w, '0'*h])
        self.instr = addr + middle + [fixed[-1]] + addr
        assert len(self.instr) == len(self.sites)
        assert sum(map(len, self.instr)) == 112*h
        commands = sum(map(len, self.instr)) + self.p
        assert commands & (commands-1) == 0

    def code(self, x):
        a = self.acts[x]
        mid = ''.join('10' if i < 8*(a+1) else '11' for i in range(16)) + '1'
        return '0'*x + '1'*(self.r-x) + mid + '1'*x + '0'*(self.r-x)

    def verify(self):
        for x, q, ys in self.rows:
            # Run the instructions in order, ignoring the empty sites.
            out = '0'*(q*self.d) + ''.join(
                expand(w) if b == '1' else '11'*len(w)
                for b, w in zip(self.code(x), self.instr))
            n, rest = divmod(len(out), self.p)
            assert rest == (q+self.acts[x]) % 18 * self.d
            assert rest <= self.sites[0]
            actual = [self.key[''.join(out[t*self.p+i] for i in self.sites)] for t in range(n)]
            assert actual == ys
        return len(self.rows)


def check_counter():
    n = 0
    for seed, r in enumerate([1, 2, 4, 8]):
        for a in range(3):
            n += Counter([(x+a) % 3-1 for x in range(r)], seed).verify()
    print(f'Counter   {n} complete packet and counter combinations')


DRAIN, SPACE = 'drain', 'space'
STOP = 7


def packet(q, pkt, widths, children):
    if pkt == DRAIN:
        return (q-1) % 18, [DRAIN] * int(q != 0)
    if pkt == SPACE:
        return q, [SPACE if q in (0, 9) else DRAIN]
    y, n, j = pkt
    toggle = n == 35 and widths[y]
    idx = min(j, 18) + (max(0, j-26) if toggle else 0)
    start = (q-idx) % 18
    step = int(j < 18 or (toggle and j >= 26))
    if y == STOP and j == 0:
        return q, [DRAIN]
    count = 1 + (q+step)//18
    r = (q+step) % 18
    if start not in (0, 9):
        return r, [DRAIN]*count
    out = []
    for i in range(count):
        u = j + (start+idx)//18 + i
        if n < 35:
            out.append((y, n+1, u))
        elif u == 36:
            out.append(SPACE)
        else:
            out.append((children[y, start//9][u//18], 18, u % 18))
    return r, out


def packets(ys):
    return [p for y in ys for p in ([SPACE] if y == SPACE else [(y, 18, j) for j in range(18)])]


def check_genera():
    rng = Random(2026)
    cases = drained = 0
    for _ in range(200):
        widths = [rng.randrange(2) for _ in range(8)]
        children = {(y, phase): [rng.randrange(7), rng.randrange(7)]
                    for y in range(7) for phase in range(2)}
        ys = [rng.choice([*range(7), SPACE]) for _ in range(1 + rng.randrange(8))]
        phase = rng.randrange(2)
        q, xs = phase*9, packets(ys)
        for _ in range(18):
            zs = []
            for pkt in xs:
                q, out = packet(q, pkt, widths, children)
                zs.extend(out)
            xs = zs
        expected = []
        for y in ys:
            if y != SPACE:
                expected.extend(children[y, phase])
                phase ^= widths[y]
        assert q == phase*9 and [x for x in xs if x != SPACE] == packets(expected)
        cases += 1
        for pos in range(len(ys)+1):
            xs = deque(packets(ys[:pos] + [STOP] + ys[pos:]))
            q = rng.choice([0, 9])
            limit = 45*len(xs) + 100
            while xs and limit:
                q, out = packet(q, xs.popleft(), widths, children)
                xs.extend(out)
                limit -= 1
            assert not xs
            drained += 1
    print(f'Genera    {cases} random generations, {drained} stop placements')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check_sources()
    check_example()
    check_coverage()
    check_table()
    check_words()
    check_counter()
    check_genera()

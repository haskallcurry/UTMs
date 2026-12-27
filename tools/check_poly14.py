"""Cross-check the polynomial-time decision compiler, including its clocks.

Build tape14 first. Python 3.9 or later with assertions enabled is required.
No expanded tape is needed. The Python side runs the counter one packet at
a time and checks both source stacks at every source-step boundary. Use
--long to run the compiled Lean queue through the 640-step example as well.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from random import Random
from subprocess import check_output, run

from check_binary14 import TABLE
from check_compact14 import Program
from check_runner import EXE, cli, simulated
from run_compact14 import Writes


BITS = (0, 1)
STAGES = ('clock', 'choose', 'count', 'pop', 'push')


def source(rows):
    table = {}
    for q, row in enumerate(rows):
        for b in BITS:
            w, side, dest = row[3*b:3*b+3]
            if w != '-':
                table[q, b] = int(w), int(side == 'R'), ord(dest)-ord('A')
    return table


def first(row):
    return [('read', x, i) for x in row for i in range(4)]


def signal(x):
    stage, _, _, cell = x
    kind = cell[0]
    if kind == 'head':
        return cell[1]
    if kind == 'timer':
        return int(stage == 'clock' and cell[1])
    _, value, pick, size = cell
    if stage == 'choose':
        return pick
    if stage == 'pop':
        return pick and value
    return size if stage in ('count', 'push') else 0


def emit(table, x, before, total):
    """Update a record using exclusive prefix parity and whole-row parity."""
    stage, state, bit, cell = x
    action = table.get((state, bit))
    head = cell[0] == 'head'
    timer = cell[0] == 'timer'
    if head:
        cell = ('head', total)
    if stage == 'clock':
        if action is None:
            return int(head and bit)
        if timer:
            cell = ('timer', cell[1] and 1-before)
        return [('pop' if total else 'choose', state, bit, cell)]
    if stage in ('count', 'choose'):
        if not (timer or head):
            side, value, pick, size = cell
            if stage == 'choose':
                pick &= 1-before
            else:
                size &= before
            cell = (side, value, pick, size)
        return [('clock' if stage == 'count' else 'count', state, bit, cell)]
    if stage == 'pop':
        if not (timer or head) and cell[2]:
            cell = (2, 0, 0, cell[3])
        cells = [cell]
        if head and action is not None:
            cells.append((1-action[1], action[0], 0, 0))
        return [('push', action[2] if action else state, total, c) for c in cells]
    assert stage == 'push'
    if timer:
        cell = ('timer', 1)
    elif not head:
        direction = action[1] if action else 0
        cell = (*cell[:2], int(cell[0] == direction), 1)
    return [('clock', state, bit, cell)] * (1+int(timer and total))


def instruction(table, packet, q):
    """Return a shift and a function of the output index."""
    if isinstance(packet, int):
        return packet-1, lambda t: 0
    kind, x, *args = packet
    i = args[-1]
    if kind == 'read':
        shift = int(signal(x) and i >= 2)
        b = ((q-int(shift and i == 3)) % 4)//2
        return shift, lambda t: ('wait', x, b, i+t)
    b = args[0]
    if kind == 'wait':
        return 0, lambda t: ('trim', x, b, q//2, i)
    p = args[1]
    v = emit(table, x, b, p)
    if kind == 'trim':
        wide = b and signal(x)
        j = i-int(wide and i > 2*p)
        shift = -int(wide and i < 4)
        if isinstance(v, int):
            return shift, lambda t: int(v and j == 0)
        return shift, lambda t: ('grow', x, b, p, 0, j)
    assert kind == 'grow'
    k = args[2]
    two = not isinstance(v, int) and len(v) == 2
    shift = int(two and i < 4)
    j = i+int(two and i+2*p >= 4)
    if k < 3:
        return shift, lambda t: ('grow', x, b, p, k+1, (j+t) % 7)
    if isinstance(v, int):
        return shift, lambda t: 0
    return shift, lambda t: ('read', v[int(two and j+t >= 4)], (j+t) % 4)


def lookup(table, packet, q):
    shift, write = instruction(table, packet, q)
    copies, next_q = divmod(q+shift+4, 4)
    return next_q, tuple(write(i) for i in range(copies))


def labels(n):
    yield 0
    yield 1
    cells = [('head', b) for b in BITS] + [('timer', b) for b in BITS]
    for side, value in [(2, 0), *product(BITS, BITS)]:
        cells.extend((side, value, a, b) for a, b in product(BITS, BITS))
    for q, b, stage, cell in product(range(n), BITS, STAGES, cells):
        x = stage, q, b, cell
        for i in range(4):
            yield 'read', x, i
        for args in product(BITS, range(5)):
            yield 'wait', x, *args
        for args in product(BITS, BITS, range(5)):
            yield 'trim', x, *args
        for args in product(BITS, BITS, range(4), range(7)):
            yield 'grow', x, *args


def repeated(group, n):
    """Concatenate n copies with ordered pairs counted across boundaries."""
    a, b = group.ones, group.zeros
    return Writes(n*a, n*b, n*group.pairs+n*(n-1)//2*a*b)


class ProgramTiming:
    """Precompute the seven lookup regions without expanding the whole file."""
    def __init__(self, p, index):
        self.p, self.index = p, index
        delta, out = p.delta, p.out
        # Each column visits every positive address once, then repeats
        # address zero. Compute its contribution from the actual child bits.
        self.areas = []
        for strip in range(7):
            children = []
            for x, d in enumerate(delta):
                slots = p.strips[1+d]
                j = slots.index(strip) if strip in slots else 0
                children.append(out[x][3-(j % 4)][j//4])
            count = sum(sum(p.codes[y]) for y in children[1:])
            count += sum((p.r-row)*bit for row, bit in zip(p.rows, p.codes[children[0]]))
            # An all-false row starts with S copies of 0111. A true
            # signal changes a single group to 1101, losing two pairs.
            tile = repeated(Writes(3, 1, 3), p.S)
            fill = (3 if strip < 3 else 2)*p.S
            tile.add_run(0, 2*fill)
            tile.add_run(1, 30*p.S-fill)
            area = repeated(tile, 2*p.r)
            area.pairs -= 2*count
            self.areas.append(area)
        self.scores = {}

    def score(self, x):
        if x not in self.scores:
            p = self.p
            code = p.codes[self.index[x]]
            w = Writes()
            for b, k in zip(code, p.address):
                w.add_run(b, 2*k)
            for i, k in enumerate(p.weights):
                w.add_run(code[p.k+1+i], 2*k*p.h)
                if i in (2, 4, 6, 7):
                    w.add_run(1, p.h)
                if i != 3:
                    w.append(self.areas[p.groups[i]])
            w.add_run(1, p.h)
            for b, k in zip(code[p.k+10:], p.address):
                w.add_run(b, 2*k)
            assert w.ones == 100*p.H
            self.scores[x] = w
        return self.scores[x]


class Timing(ProgramTiming):
    def __init__(self, table):
        entries = list(labels(1))
        self.index = {x: i for i, x in enumerate(entries)}
        assert len(self.index) == len(entries) == 35042
        delta, out = [], []
        for x in entries:
            delta.append(instruction(table, x, 0)[0])
            out.append([tuple(self.index[y] for y in lookup(table, x, q)[1]) for q in range(4)])
        super().__init__(Program(delta, out), self.index)


def evaluate(table, word, limit, timer):
    """Advance the packet queue a pass at a time, checking a direct source."""
    l, _, r = word.partition('@') if '@' in word else ('', '', word)
    stacks = [list(map(int, reversed(l))), list(map(int, r[1:]))]
    bit = int(r[0]) if r else 0
    q = state = count = 0
    width = sum(map(len, stacks))
    cap = 1 << (max(1, width)-1).bit_length()
    direction = table.get((state, bit), (0, 0, 0))[1]
    memory = [(side, b, int(side == direction), 1)
              for side, stack in enumerate(stacks) for b in stack]
    cells = [('head', 0)]+memory+[('timer', 1)]*cap
    data = first([('clock', state, bit, cell) for cell in cells])
    printed = Writes()
    initial = len(data)
    cache = {}

    def sweep():
        nonlocal data, q, count
        out = []
        count += len(data)
        for packet in data:
            if timer:
                printed.append(timer.score(packet))
            key = packet, q
            if key not in cache:
                cache[key] = lookup(table, packet, q)
            q, tail = cache[key]
            out.extend(tail)
        data = out

    views = []
    times = [0]
    for t in range(limit+2):
        row = [x[1] for x in data[::4]]
        assert q in (0, 2) and count % 2 == 0 and data == first(row)
        assert all(x[:3] == ('clock', state, bit) for x in row)
        assert row[0][-1] == ('head', q//2)
        assert len(row) == 1+width+t+cap and width+t <= cap < 2*(width+t+1)
        assert all(x[-1] == ('timer', 1) for x in row[-cap:])
        assert [[x[-1][1] for x in row if x[-1][0] == side] for side in BITS] == stacks
        left = ''.join(map(str, reversed(stacks[0])))
        right = ''.join(map(str, stacks[1]))
        views.append(f'Source step {t}  {chr(65+state)}  {left}@{bit}{right}')
        if t > limit:
            return times, None, count, None, views
        if (state, bit) not in table:
            for _ in range(100):
                sweep()
                if not data:
                    break
            assert not data and q == 3 and int(count % 2 == 0) == bit
            moves = None
            if timer:
                p = timer.p
                cells = initial*156*p.H
                zeros = cells//2-initial*p.S*p.r
                moves = printed.head_moves(256*p.H, 2, cells, zeros)
            return times, bit, count, moves, views
        for _ in range(3*cap.bit_length()):
            old = len(data)
            for _ in range(7):
                sweep()
            assert old <= len(data) <= 2*old and len(data) % 4 == 0
        if cap == width+t:
            cap *= 2
        write, side, state = table[state, bit]
        bit = stacks[side].pop(0) if stacks[side] else 0
        stacks[1-side].insert(0, write)
        times.append(count)
    raise AssertionError


def test(rows, word, limit=12, timed=False):
    arg = '_'.join(rows)
    table = source(rows)
    args = ('--poly', arg, word)
    times, b, count, moves, views = evaluate(table, word, limit, Timing(table) if timed else None)
    t = len(times)-1
    n = 2+35040*len(rows)
    k = (n-1).bit_length()
    h = (32 << k) << (2*k+10).bit_length()
    assert n == sum(1 for _ in labels(1))*len(rows)-2*(len(rows)-1)
    m = len(word.replace('@', '')) - int(bool(word) and not word.endswith('@'))
    cap = 1 << (max(1, m)-1).bit_length()
    cells = (512+624*(1+m+cap))*h+5
    assert cli(*args) == [f'{m} stack records, {cap} clock cells',
                          f'{n} packet labels, {256*h} commands per period',
                          f'{cells} cells including the trailing blank']
    for flag in ('--at', '--observe'):
        for i in sorted({0, t//2, t}):
            assert cli(*args, flag, i) == [views[i], f'Packet operations  {times[i]}',
                                           f'Target D0 events  {times[i]*256*h}']
        if b is not None:
            assert cli(*args, flag, t+1) == [
                f'No checkpoint at step {t+1}. The source halted earlier.']
    if t:
        assert cli(*args, '--record', t-1) == [f'Still running after {simulated(t-1)}.']
        assert cli(*args, '--run', t-1) == [
            f'Still running after {simulated(t-1)}.',
            f'Next source checkpoint at D0 event {times[-1]*256*h}']
    assert cli(*args, '--packets', count-1)[0].startswith('Packet limit reached')
    if b is None:
        assert cli(*args, '--packets', count)[0].startswith('Packet limit reached')
        return t, 'limit', count
    final = views[t].split('  ', 1)[1]
    answer = int(final.split('@')[1][::-1], 2)
    assert cli(*args, '--record', limit) == [f'Final source  {final}', f'Answer  {answer}']
    report = [f'Halt after {count} packet operations and cleanup',
              f'Target D0 events  {(256*count+117)*h+1}',
              f'Target final gap  {(156*count+117)*h+3}', f'Final scanned bit  {b}']
    assert cli(*args, '--run', t) == [f'Source stopped after {simulated(t)}']+report
    assert cli(*args, '--packets', count) == report
    if timed:
        assert cli(*args, '--packets', count, '--moves') == report+[f'Target head moves  {moves}']
        print(f'{arg} {word} verified {moves} head moves')
    return t, b, count


def direct_view(rows, word):
    """Count from the two actual source stacks, including stored zeros."""
    table = source(rows)
    stacks = [[], list(map(int, word[1:]))]
    bit, q, phase, total = int(word[0]), 0, 0, 0
    for t in range(641):
        if (q, bit) not in table:
            left = ''.join(map(str, reversed(stacks[0])))
            right = ''.join(map(str, stacks[1]))
            return t, chr(65+q), f'{left}@{bit}{right}', total
        n = len(word)-1+t
        k = (max(1, n)-1).bit_length()
        cap = 1 << k
        w, d, q = table[q, bit]
        remaining = len(stacks[d])
        split = 0
        for _ in range(k):
            remaining = (remaining+1)//2
            split += remaining
        bit = stacks[d].pop(0) if stacks[d] else 0
        stacks[1-d].insert(0, w)
        full = n == cap
        total += 28*((3*k+3)*(n+cap+1)+1) + 2*(cap+n+split+bit+phase-full) + 6*(1+cap*full)
        phase = full
    raise AssertionError('Expected a halt by step 640')


def self_test(long):
    alphabet = ['L']+[x for x in TABLE if x != 'L']
    names = {state: chr(65+i) for i, state in enumerate(alphabet)}
    program = '_'.join(''.join('---' if a == 'halt' else a[:2]+names[a[2]]
                                for a in TABLE[q]) for q in alphabet)
    args = ('--poly', program, '111010110110011')
    expected = ['Halt after 459498145 packet operations and cleanup',
                'Target D0 events  126305888467878412289',
                'Target final gap  76967650834186764291', 'Final scanned bit  0']
    assert cli(*args, '--run', 640) == ['Source stopped after 640 simulated steps']+expected
    assert direct_view(program.split('_'), args[2]) == (
        640, 'D', '0101010101010101010101011111011011111111110@0', 459450112)
    checkpoint = ['Source step 640  D  0101010101010101010101011111011011111111110@0',
                  'Packet operations  459450112', 'Target D0 events  126292685131746377728']
    assert cli(*args, '--at', 640) == checkpoint
    assert cli(*args, '--at', 641) == ['No checkpoint at step 641. The source halted earlier.']
    if long:
        lines = check_output([str(EXE), *args, '--packets', '459498145'], text=True, timeout=900)
        assert lines.splitlines() == expected
        lines = check_output([str(EXE), *args, '--record', '640'], text=True, timeout=900)
        assert lines.splitlines() == ['Final source  '+checkpoint[0].split('  ', 1)[1], 'Answer  0']
        print('The self-simulation passed all 459498145 packet operations and full tape readout')


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--long', action='store_true', help='execute all 459498145 packets')
    args = parser.parse_args()
    rng = Random(1402)
    answers = Counter()
    steps = count = 0
    for i in range(84):
        if i < 4:
            source_row, word = [('------', '0'), ('---1LA', '1'), ('1RA---', '1@01'),
                                ('---1RA', '10@11110')][i]
            rows = [source_row]
        else:
            n = rng.randrange(1, 10)

            def instruction():
                if rng.randrange(3) == 0:
                    return '---'
                return rng.choice('01') + rng.choice('LR') + chr(65+rng.randrange(n))

            rows = [instruction()+instruction() for _ in range(n)]
            data = ''.join(rng.choices('01', k=rng.randrange(24)))
            head = rng.randrange(len(data)+1)
            word = data[:head]+'@'+data[head:]
        t, b, k = test(rows, word, timed=i < 4)
        answers[b] += 1
        steps += t
        count += k
    print(f'{sum(answers.values())} cases, {steps} steps, {count} packets, {dict(answers)}')
    for invalid in [[], ['1RA1RA', '0', '--at', '-1'], ['------', '1', '--observe', 'zz'],
                    ['------', '', '--record', '-1'], ['------', '0', '--packets', '-1'],
                    ['------', '0', '--run', 'abc'],
                    ['------', '1', '--moves'], ['------', '1', '--run', '3', '--moves']]:
        assert run([EXE, '--poly', *invalid], capture_output=True, timeout=5).returncode != 0
    self_test(args.long)


if __name__ == '__main__':
    main()

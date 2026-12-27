"""Reconstruct the one-packet records and verify the resulting binary files.

Build tape14 first. Python 3.9 or later with assertions enabled is required.
Use --long to include the 640-step self-simulation and the four-state file.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from subprocess import run
from tempfile import TemporaryDirectory

from check_binary14 import TABLE
from check_poly14 import BITS, source
from check_reduce14 import image, measure, quotient
from check_runner import EXE, cli, simulated
from run_compact14 import read_bit


def row(s, cells):
    return [('header', s, 0, i) for i in range(4)]+[('read', s, x) for x in cells]


def signal(stage, x):
    _, value, pick, base, active = x
    if stage == 'pick':
        return pick
    if stage == 'clock':
        return base*active
    if stage == 'pop':
        return pick*value
    return (1-base)*active


def item(table, q, b, side, v, base):
    d = table.get((q, b), (0, 0, 0))[1]
    return side, v, int(side == d), base, 1


def update(table, s, p, x=None, before=0):
    """Update a record or return the next state and optional insertion."""
    k, q, b = s
    if k == 'pop':
        write, side, dest = table[q, b]
        bit = p % 2
        if x is None:
            return ('pick', dest, bit), item(table, dest, bit, 1-side, write, 0)
        e, y, pick, base, _ = x
        if pick:
            e, y = 2, 0
        return item(table, dest, bit, e, y, base)
    if x is None:
        stage = dict(pick='clock', clock='promote' if p == 1 else 'count',
                     count='pick', promote='pop')[k]
        return (stage, q, b), None
    side, value, pick, base, active = x
    if k == 'clock' and base:
        active &= int(before == 0)
    elif k == 'pick':
        pick &= int(before == 0)
    elif k == 'count' and not base:
        active &= int(before == 3)
    elif k == 'promote':
        base |= int(p == 3)
        active = 1
    return side, value, pick, base, active


def action(table, x, q):
    """Four-position rule. The shift is independent of the current q."""
    if x == 'pad':
        return 0, lambda t: 'drop'
    if x in ('drain', 'drop'):
        return -1, lambda t: 'drain'
    kind, s, *args = x
    stop = s[0] == 'pick' and s[1:] not in table
    if kind == 'header':
        k, i, *info = args
        if k == 0:
            if stop:
                return int(s[2] and i == 0)-1, lambda t: 'drain'
            return 0, lambda t: ('header', s, 1, i)
        if k == 1:
            return 0, lambda t: ('header', s, 2, i, q)
        p, = info
        if k == 2:
            return int(i < 3-p), lambda t: ('header', s, 3, i, p)
        ns, ins = update(table, s, p)
        if ins is None:
            return -int(i < 3-p), lambda t: ('header', ns, 0, i)
        return int(i >= 3-p), lambda t: ('read', ns, ins) if t else ('header', ns, 0, i)
    if kind == 'read':
        if stop:
            return -1, lambda t: 'drain'
        a = signal(s[0], args[0])
        waiting = 'wait', s, args[0], q, int(a and q != 3)
        return a, lambda t: 'pad' if q == 3 and a and not t else waiting
    if kind == 'wait':
        cell, before, undo = args
        ns, _ = update(table, s, q)
        y = update(table, s, q, cell, before)
        return 0, lambda t: ('trim', ns, y, undo)
    if kind == 'trim':
        y, undo = args
        return -undo, lambda t: ('reset', s, y)
    assert kind == 'reset'
    return 0, lambda t: ('read', s, args[0])


def rule(table, x):
    shifts, rows = set(), []
    for q in range(4):
        d, f = action(table, x, q)
        shifts.add(d)
        rows.append(tuple(f(i) for i in range((q+d+4)//4)))
    shift, = shifts
    return shift, rows


def program(n, table, stacks, bit):
    values = [(2, 0), *product(BITS, BITS)]
    roots = []
    for q, b in product(range(n), BITS):
        roots.extend(row(('pick', q, b), [item(table, q, b, s, v, r)
                                         for s, v in values for r in BITS]))
    p, colors = quotient(roots, lambda x: rule(table, x))
    start = [(s, v) for s, stack in enumerate(stacks) for v in stack] or [(2, 0)]
    h = 1
    while 4*h < len(start):
        h *= 4
    cells = [item(table, 0, bit, s, v, int(i < h)) for i, (s, v) in enumerate(start)]
    return p, colors, row(('pick', 0, bit), cells)


def evaluate(table, stacks, bit, data, limit):
    """Execute every pass and compare the stacks against the direct source."""
    initial = len(data)-4
    q = state = count = 0
    cache = {}

    def sweep():
        nonlocal data, q, count
        count += len(data)
        out = []
        for x in data:
            if x not in cache:
                cache[x] = rule(table, x)
            d, outputs = cache[x]
            out.extend(outputs[q])
            q = (q+d) % 4
        data = out

    for t in range(limit+1):
        m = initial+t
        k = max(0, (m-1).bit_length()-1)//2
        h = 4**k
        assert h <= m <= 4*h and len(data) == 4+m
        assert q == count % 2 == 0
        mem = [x[2] for x in data[4:]]
        assert [[x[1] for x in mem if x[0] == side] for side in BITS] == stacks
        assert sum(x[3] for x in mem) == h
        assert mem == [item(table, state, bit, x[0], x[1], x[3]) for x in mem]
        assert data == row(('pick', state, bit), mem)
        if (state, bit) not in table:
            predict = count+4*len(data)-3+bit
            while data:
                assert count < predict
                sweep()
            assert q == 3 and int(count % 2 == 0) == bit and predict == count
            return t, bit, count
        w, side, state = table[state, bit]
        a = len(stacks[side])
        bit = stacks[side].pop(0) if stacks[side] else 0
        stacks[1-side].insert(0, w)
        cost = (3*k+4)*4*len(data)
        for i in range(k+1):
            d = 4**i
            cost += 2*((h//d)//4+((m-h)//d)//4+((a+d-1)//d)//4)
        old = count
        for _ in range(3*k+4):
            assert q == 0
            sig = sum(signal(x[1][0], x[2]) for x in data[4:])
            start = count
            for _ in range(4):
                sweep()
            assert count-start == 4*(4+m)+2*(sig//4)
        assert count-old == cost
    return limit+1, None, count


def test(rows, tape, limit=9, path=None, detailed=True):
    table = source(rows)
    left, _, right = tape.partition('@') if '@' in tape else ('', '', tape)
    bit = int(right[0]) if right else 0
    stacks = [list(map(int, left[::-1])), list(map(int, right[1:]))]
    p, colors, labels = program(len(rows), table, stacks, bit)
    data = [colors[x] for x in labels]
    args = ('--solo', '_'.join(rows), tape)
    cells = (512+156*len(data))*p.H+5
    if detailed:
        assert cli(*args) == [f'{5200*len(rows)+3} original packet labels, '
                              f'{len(p.delta)} retained classes',
                              f'{512*p.H} program cells, {cells} cells including the trailing blank',
                              f'{(cells+7)//8} bytes, 3 padding bits']
        print(f'{args[1]} {tape}, {len(colors)} reachable labels, {len(p.delta)} classes')
    t, b, k = evaluate(table, stacks, bit, labels, limit)
    if b is None:
        assert cli(*args, '--run', limit) == [f'Still running after {simulated(limit)}.']
        assert cli(*args, '--packets', k-1)[0].startswith('Packet limit reached')
        return t, b, k
    events, final = (256*k+117)*p.H+1, (156*k+117)*p.H+3
    assert read_bit(final) == b
    readings = [f'Target D0 events  {events}', f'Target final gap  {final}', f'Final scanned bit  {b}']
    assert cli(*args, '--run', t) == [f'Halt after {simulated(t)}']+readings
    lines = [f'Halt after {k} packet operations and cleanup']+readings
    if detailed:
        if t:
            assert cli(*args, '--run', t-1) == [f'Still running after {simulated(t-1)}.']
        assert cli(*args, '--packets', k-1)[0].startswith('Packet limit reached')
        done, moves = measure(p, data, 0, 0, k)
        assert done == k
        assert cli(*args, '--packets', k, '--moves') == lines+[f'Target head moves  {moves}']
        print(f'{k} operations, {moves} head moves, final bit {b}')
        if path:
            image(path, args, p, data, 0, 0, cells, (k, events, final, moves))
    else:
        assert cli(*args, '--packets', k+1) == lines
    return t, b, k


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--long', action='store_true', help='include the 724 MiB file and self-run')
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/'example.bin'
        test(['------'], '0', path=path)
        test(['---1LA'], '1', path=path)
        test(['1RA---'], '1@01', path=path)
        test(['0LB1LB', '1LC1LC', '0RD1RD', '------'], '011', path=path if args.long else None)
        for bad in [[], ['1RA1RA', '0', '--at', '0'], ['------', '1', '--packets', '-1'],
                    ['------', '1', '--export', path, 'x'], ['------', '0', '--run', 'abc']]:
            assert run([EXE, '--solo', *bad], capture_output=True).returncode and not path.exists()
    rng = Random(4142)
    answers = Counter()
    count = 0
    # In particular cross base changes at 4, 16, 64 and 256 records.
    for n in (1, 4, 16, 64, 256):
        for tape in ('1'+'1'*n, '1'+'0'*n):
            _, bit, k = test(['---1RA'], tape, 4, detailed=False)
            answers[bit] += 1
            count += k
    for _ in range(44):
        n = rng.randrange(1, 4)

        def action_code():
            if rng.randrange(5) == 0:
                return '---'
            return rng.choice('01')+rng.choice('LR')+chr(65+rng.randrange(n))

        rows = [action_code()+action_code() for _ in range(n)]
        data = ''.join(rng.choices('01', k=rng.randrange(26)))
        head = rng.randrange(len(data)+1)
        _, bit, k = test(rows, data[:head]+'@'+data[head:], detailed=False)
        answers[bit] += 1
        count += k
    print(f'{sum(answers.values())} additional cases, {count} packet operations, {dict(answers)}')
    if args.long:
        states = ['L']+[x for x in TABLE if x != 'L']
        names = {state: chr(65+i) for i, state in enumerate(states)}
        rows = [''.join('---' if a == 'halt' else a[:2]+names[a[2]] for a in TABLE[q]) for q in states]
        assert test(rows, '111010110110011', 640) == (640, 0, 13539169)


if __name__ == '__main__':
    main()

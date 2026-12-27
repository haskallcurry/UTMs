"""Reconstruct the reduced packet programs and check their binary files.

Run lake --wfail build tape14 first. Requires Python 3.9 or later and
enabled assertions. Use --long for a full 880 MiB decision file and a
packet-level execution of the 640-step self-simulation.
"""
from argparse import ArgumentParser
from collections import deque
from hashlib import sha256
from itertools import product, zip_longest
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from check_binary14 import TABLE
from check_compact14 import Program, controller
from check_output import DUMMY
from check_poly14 import BITS, ProgramTiming, evaluate, first, instruction, lookup, source
from check_runner import EXE, cli, simulated
from run_compact14 import Period, Writes, commands, load_data, read_answer, read_bit, runs


def quotient(roots, rule):
    """Use nested tuples of child classes, retaining the four row boundaries."""
    order = list(dict.fromkeys(roots))
    graph = {}
    seen = set(order)
    for x in order:
        d, rows = graph[x] = rule(x)
        assert [len(row) for row in rows] == [(4+d+q)//4 for q in range(4)]
        for row in rows:
            for y in row:
                if y not in seen:
                    seen.add(y)
                    order.append(y)
    colors = dict.fromkeys(order, 0)
    while True:
        blocks = {}
        new = {}
        for x, (shift, rows) in graph.items():
            key = shift, tuple(tuple(colors[y] for y in row) for row in rows)
            new[x] = blocks.setdefault(key, len(blocks))
        if new == colors:
            break
        colors = new
    delta, out = zip(*blocks)
    return Program(delta, out), colors


def compact(n, table, stacks, b):
    actions = {k: (w, 'LR'[side], q) for k, (w, side, q) in table.items()}
    ids, delta, rows = controller(n, actions)
    letters = [DUMMY]+[('broadcast', q, 0, tag) for q in range(n)
                       for tag in ('begin', 'L', 'R', 'end')]
    roots = [ids[x]+j for x in letters for j in range(4)]
    p, colors = quotient(roots, lambda x: (delta[x], rows[x]))
    left, right = [sum(v << i for i, v in enumerate(xs)) for xs in stacks]
    s = 1 << (left+right+1).bit_length()
    tags = [1]+[2]*left+[3]*right+[4]+[0]*(s-left-right-2)
    data = [colors[ids[letters[tag]]+j] for tag in tags for j in range(4)]
    offset = s if s < p.H else 27*s*156*p.H
    return p, colors, data, 2*b, offset, len(delta)


def decision(n, table, stacks, b):
    def records(q, bit, values):
        d = table.get((q, bit), (0, 0, 0))[1]
        return [(side, v, int(side == d), 1) for side, v in values]

    def rule(x):
        return instruction(table, x, 0)[0], [lookup(table, x, q)[1] for q in range(4)]

    roots = []
    for q, bit in product(range(n), BITS):
        cells = [('head', 0), ('timer', 1)] + records(q, bit, product(BITS, BITS))
        roots.extend(first([('clock', q, bit, c) for c in cells]))
    p, colors = quotient(roots, rule)
    values = [(side, v) for side, stack in enumerate(stacks) for v in stack]
    cap = 1 << (max(1, len(values))-1).bit_length()
    cells = [('head', 0)]+records(0, b, values)+[('timer', 1)]*cap
    data = [colors[x] for x in first([('clock', 0, b, c) for c in cells])]
    return p, colors, data, 0, 0, 35040*n+2


def measure(p, data, q, offset, limit):
    """Execute the projected four-position queue with physical statistics."""
    timer = ProgramTiming(p, range(len(p.delta)))
    cells = (len(data)*156+39*q)*p.H
    zeros = cells//2-len(data)*p.S*p.r
    writes = Writes()
    todo = deque(data)
    for k in range(limit+1):
        if not todo:
            assert q == 3
            return k, writes.head_moves(256*p.H, offset+2, cells, zeros)
        x = todo.popleft()
        todo.extend(p.out[x][q])
        q = (q+p.delta[x]) % 4
        writes.append(timer.score(x))
    return None


def image(path, args, p, data, q, offset, cells, expected):
    opts = [EXE, *args, '--export', path]
    assert run([*opts, '0'], capture_output=True).returncode and not path.exists()
    check_output(opts, timeout=600)
    assert run(opts, capture_output=True).returncode
    assert path.stat().st_size == (cells+7)//8
    digest = sha256()
    with path.open('rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            digest.update(chunk)
    with path.open('rb') as f:
        raw = commands(f)
        assert len(raw) == 256*p.H and raw.count('1') == 156*p.H
        for a, b in zip_longest(runs(raw), p.build()):
            assert a == b, (a, b)
        cycle = Period(raw)
        del raw
        gap, body = load_data(f)
    assert gap == offset+2
    i = 0
    for x in data:
        packet = p.packet(x)
        assert memoryview(body)[i:i+len(packet)] == packet
        i += len(packet)
    assert body[i:] == b'\xaa'*(q*39*p.H//8)
    actual = cycle.run(gap, body, expected[0], moves=True)
    assert actual == expected, (actual, expected)
    print(f'{path.stat().st_size} bytes and {actual[0]} periods verified, SHA-256 {digest.hexdigest()}')
    path.unlink()


def test(mode, program, tape, path=None):
    decision_mode = mode == '--poly'
    rows = program.split('_')
    table = source(rows)
    left, _, right = tape.partition('@') if '@' in tape else ('', '', tape)
    bit = int(right[0]) if right else 0
    stacks = [list(map(int, left[::-1])), list(map(int, right[1:]))]
    build = decision if decision_mode else compact
    p, colors, data, q, offset, before = build(len(rows), table, stacks, bit)
    args = (mode, program, tape, '--reduce')
    cells = (512+156*len(data)+39*q)*p.H+offset+5
    pad = -cells % 8
    unit = 'bit' if pad == 1 else 'bits'
    assert cli(*args) == [f'{before} original packet labels, {len(p.delta)} retained classes',
                          f'{512*p.H} program cells, {cells} cells including the trailing blank',
                          f'{(cells+7)//8} bytes, {pad} padding {unit}']
    print(f'{mode} {program} {tape} verified {before} labels, {len(colors)} reachable, '
          f'{len(p.delta)} classes')
    times, bit, total, _, views = evaluate(table, tape, 4, None)
    if bit is None:
        assert cli(*args, '--run', 4) == ['Still running after 4 simulated steps.']
        assert measure(p, data, q, offset, 20000) is None
        assert cli(*args, '--packets', 20000, '--moves')[0].startswith('Packet limit reached')
        return
    t = len(times)-1
    answer = int(views[-1].split('@')[1][::-1], 2)
    k = total if decision_mode else (102*8**t-27)*(len(data)//4)+answer
    done, moves = measure(p, data, q, offset, k)
    assert k == done
    events, final = (256*k+117)*p.H+1, offset+(156*k+117)*p.H+3
    if decision_mode:
        assert read_bit(final) == bit
        result = f'Final scanned bit  {bit}'
    else:
        assert read_answer(final) == answer
        result = f'Answer  {answer}'
    readings = [f'Target D0 events  {events}', f'Target final gap  {final}', result]
    if t:
        assert cli(*args, '--run', t-1) == [f'Still running after {simulated(t-1)}.']
    assert cli(*args, '--run', t) == [f'Halt after {simulated(t)}']+readings
    assert cli(*args, '--packets', k-1)[0].startswith('Packet limit reached')
    report = [f'Halt after {k} packet operations and cleanup']+readings
    assert cli(*args, '--packets', k) == report
    assert cli(*args, '--packets', k+7, '--moves') == report+[f'Target head moves  {moves}']
    if path:
        image(path, args, p, data, q, offset, cells, (k, events, final, moves))


def self_test():
    states = ['L']+[x for x in TABLE if x != 'L']
    names = {state: chr(65+i) for i, state in enumerate(states)}
    program = '_'.join(''.join('---' if a == 'halt' else a[:2]+names[a[2]]
                                for a in TABLE[q]) for q in states)
    args = ('--poly', program, '111010110110011', '--reduce')
    p, colors, *_ = decision(14, source(program.split('_')), [[], []], 1)
    assert len(p.delta) == 27702 and 256*p.H == 2**34
    print(f'Self-simulation has {len(colors)} reachable labels in {len(p.delta)} classes')
    k = 459498145
    readings = [f'Target D0 events  {(256*k+117)*p.H+1}',
                f'Target final gap  {(156*k+117)*p.H+3}', 'Final scanned bit  0']
    assert cli(*args, '--run', 640) == ['Halt after 640 simulated steps']+readings
    report = check_output([EXE, *args, '--packets', str(k), '--moves'], text=True, timeout=900)
    readings.append('Target head moves  162608983355873413064304956661477979851')
    assert report.splitlines() == [f'Halt after {k} packet operations and cleanup']+readings
    print(f'Checked all {k} packet operations of the reduced self-simulation')


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--long', action='store_true', help='include the larger file and self-run')
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp)/'reduced.bin'
        for mode in ('--compact', '--poly'):
            test(mode, '------', '1', path)
            test(mode, '---1LA', '1', path if args.long or mode == '--compact' else None)
            test(mode, '1RA---', '1@01', path if mode == '--compact' else None)
            test(mode, '1RA1RA', '0')
            test(mode, '0LB1LB_1LC1LC_0RD1RD_------', '011')
            for tail in [('--run', '-1'), ('--export', path, 'x'), ('--packets', 'xx'),
                         ('--observe', '1'), ('--packets', '100', '--run')]:
                assert run([EXE, mode, '------', '1', '--reduce', *tail],
                           capture_output=True).returncode and not path.exists()
    # Do not expand an enormous unary input just to discover that the budget is short.
    for i in [17, 18, 19, 80, 200]:
        x = '1'*i
        opts = ('--compact', '------', x, '--reduce')
        assert cli(*opts, '--packets', 1000)[0].startswith('Packet limit reached')
        answer = (1 << i)-1
        report = cli(*opts, '--run', 0)
        assert report[-1] == f'Answer  {answer}' and read_answer(int(report[2].split()[-1])) == answer
    if args.long:
        self_test()


if __name__ == '__main__':
    main()

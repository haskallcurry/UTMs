"""Cross-check tape14 --run against direct simulations of finite source tapes.

Run lake build tape14 first. Requires Python 3.9 or later and enabled
assertions. For the compact compiler this tests the arithmetic runner.
Use check_compact14.py for execution of the serialized tape.
"""

from collections import Counter
from random import Random
from subprocess import check_output

from check_binary14 import ROOT, TABLE
from check_output import decode_gap, decode_repeated, scale
from run_compact14 import read_answer


EXE = ROOT / '.lake/build/bin/tape14'


def cli(*args):
    return check_output([str(EXE), *map(str, args)], text=True, timeout=30).splitlines()


def simulated(n):
    return '1 simulated step' if n == 1 else f'{n} simulated steps'


def run(table, state, tape, head, limit):
    """Use a set of occupied cells with an unbounded blank background."""
    occupied = {i for i, b in enumerate(tape) if b == '1'}
    for t in range(limit+1):
        bit = int(head in occupied)
        action = table[state][bit]
        if action in ('halt', '---'):
            return t, head, occupied
        write, direction, state = action
        (occupied.add if write == '1' else occupied.discard)(head)
        head += 1 if direction == 'R' else -1
    return None


def measurements(lines, states, size, t, value, padded=False):
    """Count complete packets by summing the costs of individual generations."""
    row = size
    packets = 0
    for _ in range(t):
        packets += 3472*row
        row *= 8
    packets += 1216*row + value
    unit = scale(states)
    gap = (18*(packets + (496*size if padded else 0))+17)*unit + 3
    events = (32*packets+17)*unit + 1
    assert f'Halt after {simulated(t)}' in lines
    assert f'Target D0 events  {events}' in lines
    assert f'Target final gap  {gap}' in lines
    return gap, events


def compact_measurements(lines, n, s, t, value):
    k = (46+420*n).bit_length()
    H = (32 << k) << (2*k+10).bit_length()
    bias = s if s < H else 27*s*156*H
    p = sum(189*s*8**j for j in range(t)) + 75*s*8**t + value
    gap = bias + (156*p+117)*H + 3
    assert lines == [f'Halt after {simulated(t)}',
                     f'Target D0 events  {(256*p+117)*H+1}',
                     f'Target final gap  {gap}', f'Answer  {value}']
    assert read_answer(gap) == value and cli('--read-compact', gap) == [str(value)]


def check_source(rng):
    n = rng.randrange(1, 10)
    names = 'ABCDEFGHI'[:n]

    def action():
        if rng.randrange(5) == 0:
            return '---'
        return rng.choice('01') + rng.choice('LR') + rng.choice(names)

    table = {q: [action(), action()] for q in names}
    arg = '_'.join(''.join(row) for row in table.values())
    tape = ''.join(rng.choices('01', k=rng.randrange(16)))
    head = rng.randrange(len(tape)+1)
    limit = rng.choice([0, 1, 5, 50])
    lines = cli(arg, tape[:head]+'@'+tape[head:], '--run', limit)
    compact = cli('--compact', arg, tape[:head]+'@'+tape[head:], '--run', limit)
    result = run(table, 'A', tape, head, limit)
    if result is None:
        assert compact == lines and lines[0].startswith(f'Still running after {simulated(limit)}.')
        return 'limit'
    t, x, occupied = result
    y = sum(1 << (i-x) for i in occupied if i >= x)
    left = int(tape[:head] or '0', 2)
    right = int(tape[head+1:][::-1] or '0', 2)
    size = 1 << (left + right + 1).bit_length()
    compact_measurements(compact, n, size, t, y)
    gap, _ = measurements(lines, n, size, t, y, padded=True)
    assert decode_gap(gap) == y and f'Answer  {y}' in lines
    return 'halt'


def check_fixed(k, word=None):
    a = ((k+1) & -(k+1)).bit_length()-1
    n = k >> (a+1)
    inner = bin(n)[2:][::-1] if n else ''
    arg = ('--fixed', k) if word is None else ('--wrap', word)
    limit = 700
    lines = cli(*arg, '--run', limit)
    assert lines[0] == f'{k} copies, inner word {inner or "(blank)"}'
    assert lines[2] == f'Preamble steps  {a+2}'
    original = run(TABLE, 'L', inner, 0, limit-a-2)
    if original is None:
        # A finite prefix cannot certify divergence. Check the Lean verdicts
        # on the initial counts against the independently proved examples.
        if k <= 7:
            assert lines[3].startswith('Diverges.')
        assert lines[3].startswith(('Diverges.', 'Still running'))
        return 'sweep' if lines[3].startswith('Diverges.') else 'limit'
    t, x, occupied = original
    y = sum(1 << (x-i) for i in occupied if i <= x)
    gap, events = measurements(lines, 15, k+2, a+2+t, y)
    assert cli('--from-events', events) == [str(gap)]
    if word is not None:
        assert decode_repeated(gap) == y
        g = 0
        while x-g-2 in occupied:
            g += 1
        assert lines[-1] == f'Inner final gap  {g}'
        assert cli('--unwrap', gap) == [str(g)]
    return 'halt'


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    rng = Random(147)
    print('Binary sources', dict(Counter(check_source(rng) for _ in range(120))))
    for k in [18, 19, 20, 64, 128]:
        # Include both sides of the compact compiler's offset threshold.
        value = (1 << k)-2
        lines = cli('--compact', '------', '1'+bin(value)[2:][::-1], '--run', 0)
        compact_measurements(lines, 1, 1 << k, 0, 2*value+1)
    print('Compact offsets verified below, at and above the threshold')
    print('Fixed counts', dict(Counter(check_fixed(k) for k in range(96))))
    words = ['', '1', '11', '1101', '0110', '111010110110011', '1010111010101011011010']
    checks = Counter()
    for word in words:
        stack = '1'*(len(word)+3)+'0'+word
        checks[check_fixed(int(stack[::-1], 2), word)] += 1
    print('Wrapped words', dict(checks))


if __name__ == '__main__':
    main()

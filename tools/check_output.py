"""Cross-check the numerical compiler in UTMs/Binary14/Result.

Compare a direct cell-by-cell source run with a packet-by-packet execution
of its translated program. The full physical target tape is too large to
materialize, so use the scale from the word compiler for the last step.
The companion check_binary14.py also measures gaps on actual short tapes.
Requires Python 3.9 or later and enabled assertions.
"""

from collections import deque
from functools import cache
from itertools import product


def decode_gap(length):
    """Recover a source's binary output from the run length alone."""
    x = max(0, length - 3)
    if not x:
        return 0
    odd = x // (x & -x)
    clock = odd // 18
    return clock % (1 << max(0, clock.bit_length() - 10))


def scale(states):
    """Physical cells in a single counter unit."""
    labels = 19 + 1448 * (2 + 20 * states)
    r = 1 << (labels - 1).bit_length()
    spacing = 1 << (2*r + 33).bit_length()
    h = 16 * r * spacing
    H = 4 * (256*h)
    return 8 * h * H


def source(table, left, bit, right):
    """State 0 starts at position 0. Either stack is nearest bit first."""
    tape = {0} if bit else set()
    for side, value in [(-1, left), (1, right)]:
        for i in range(value.bit_length()):
            if value & (1 << i):
                tape.add(side * (i+1))
    state = head = steps = 0
    while (state, int(head in tape)) in table:
        write, direction, state = table[state, int(head in tape)]
        (tape.add if write else tape.discard)(head)
        head += 1 if direction == 'R' else -1
        steps += 1
        assert steps <= 3  # Test machines have acyclic control flow.
    return steps, sum(1 << (i-head) for i in tape if i >= head)


# The four fields of a letter are its stage, source state, bit and role.
DUMMY = ('dummy', 0, 0, '')
STOP = ('stop', 0, 0, '')


def width(table, letter):
    stage, state, bit, role = letter
    if stage == 'reset':
        return role == 'end' and bit
    if stage == 'main':
        return role == table[state, bit][1]
    return False


def children(table, letter, phase):
    stage, state, bit, role = letter
    if stage == 'broadcast':
        if (state, phase) in table:
            return ('reset', state, phase, role), DUMMY
        return (STOP if role == 'begin' else DUMMY), DUMMY
    if stage == 'reset':
        return ('main', state, bit, role), DUMMY
    if stage == 'dummy':
        return DUMMY, DUMMY
    assert stage == 'main'
    write, direction, dest = table[state, bit]

    def tag(kind):
        return 'broadcast', dest, 0, kind

    if role == 'begin':
        return tag(role), (tag('L') if direction == 'R' and write else DUMMY)
    if role == 'end':
        if direction == 'L' and write:
            return tag('R'), tag(role)
        return tag(role), DUMMY
    if role == direction:
        return (tag(role) if phase else DUMMY), DUMMY
    return tag(role), tag(role)


def controller(table):
    """Compile the finite lookup lazily, using (counter, packet) as key."""
    @cache
    def step(q, packet):
        # Integers are delays in the terminal pass.
        if isinstance(packet, int):
            if packet:
                return q, (packet-1,)
            return (q-1) % 18, (0,) if q else ()

        stage, letter, long, marked, j = packet
        if stage == 0 and letter == STOP and j == 0:
            assert q in (0, 9)
            return q, (18 if q == 0 else 10,)
        if stage in (0, 1):
            slope = (-1 if long else 1) if stage == 0 else int(long)
            before = slope * min(j, 18)
            delta = slope if j < 18 else 0
        else:
            toggle = stage == 35 and width(table, letter)
            before = min(j, 18) + (max(0, j-26) if toggle else 0)
            delta = int(j < 18 or (toggle and j >= 26))

        # Invert the displacements of the previous packets in this block.
        start = (q-before) % 18
        first = j + (start+before)//18
        count = 1 + (q+delta)//18
        end = (q+delta) % 18
        if start not in (0, 9):
            assert stage == 0
            return end, tuple(2 if marked and j == t == 0 else 0 for t in range(count))

        def output(k):
            if stage == 0:
                return 1, letter, long, marked, k
            if stage < 35:
                return max(19, stage+1), letter, False, False, k
            a, b = children(table, letter, start//9)
            if k < 18:
                mark = letter[0] == 'broadcast' and letter[3] == 'R'
                return 0, a, False, mark, k
            return 0, b, bool(start and toggle), False, k-18

        return end, tuple(output(first + t) for t in range(count))

    return step


def check(table, states, left, bit, right):
    steps, answer = source(table, left, bit, right)
    step = controller(table)
    roles = ['begin'] + ['L']*left + ['R']*right + ['end']
    row = [('broadcast', 0, 0, role) for role in roles]
    initial = 1 << (len(row)-1).bit_length()
    row += [DUMMY] * (initial-len(row))
    packets = deque((0, letter, False, False, j) for letter in row for j in range(18))
    q = 9*bit
    size = initial << (3*steps + 1)
    elapsed = 0
    # The independent source calculation supplies a time bound and an oracle.
    # Run until the packet queue actually empties.
    limit = 857 * size
    while packets:
        q, out = step(q, packets.popleft())
        packets.extend(out)
        elapsed += 1
        assert elapsed < limit
    assert q == 17
    clock = 496 * initial + elapsed
    assert clock == 856 * size + answer
    gap = (18*clock + q) * scale(states) + 3
    assert decode_gap(gap) == answer
    return elapsed, answer


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    assert scale(1) == 1 << 85
    total = cases = 0
    for left, bit, right in product(range(3), range(2), range(3)):
        for action in [None, *product(range(2), 'LR', [1])]:
            table = {} if action is None else {(0, bit): action}
            ticks, _ = check(table, 1 if action is None else 2, left, bit, right)
            total += ticks
            cases += 1
    print(f'Immediate and one-step halts    {cases} cases, {total} packet updates')

    # The three-step source in Result/Example.lean writes a new low bit.
    prepend = {}
    for b in (0, 1):
        prepend[0, b] = b, 'L', 1
        prepend[1, b] = 1, 'L', 2
        prepend[2, b] = b, 'R', 3
    ticks, result = check(prepend, 4, 0, 0, 3)
    assert result == 13
    print(f'Twice plus one                 6 maps to {result}, {ticks} packet updates')


if __name__ == '__main__':
    main()

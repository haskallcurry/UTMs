"""Cross-check the numerical compiler in UTMs/Binary14/Result.

Compare a direct cell-by-cell source run with a packet-by-packet execution
of its translated program. The full physical target tape is too large to
materialize, so use the scale from the word compiler for the last step.
The companion check_binary14.py also measures gaps on actual short tapes.
Requires Python 3.9 or later and enabled assertions.
"""

from argparse import ArgumentParser
from collections import deque
from functools import cache
from itertools import product


def measure(length):
    """Recover the packet clock, including any initial offset."""
    x = max(0, length - 3)
    if not x:
        return 0
    odd = x // (x & -x)
    return odd // 18


def decode_gap(length):
    """Read the compiler with a padded row and an initial offset."""
    clock = measure(length)
    return clock % (1 << max(0, clock.bit_length() - 10))


def decode_repeated(length):
    """Read the compiler whose input varies by just one repetition count."""
    m = measure(length)
    if not m:
        return 0
    d = (m.bit_length() - 1) // 2 + 1
    high = ((m + (1 << d)) >> (d + 1)) << (d + 1)
    initial = high // (high & -high) // 107 if high else 0
    return max(0, m + 496*initial - high)


def scale(states):
    """Physical cells in a single counter unit."""
    labels = 19 + 1448 * (2 + 20 * states)
    r = 1 << (labels - 1).bit_length()
    spacing = 1 << (2*r + 33).bit_length()
    h = 16 * r * spacing
    H = 4 * (256*h)
    return 8 * h * H


def source_trace(table, left, bit, right, limit):
    """Track every source cell, then convert to the two stack numbers."""
    tape = {0} if bit else set()
    for side, value in [(-1, left), (1, right)]:
        for i in range(value.bit_length()):
            if value & (1 << i):
                tape.add(side * (i+1))
    state = head = 0
    trace = []
    while True:
        l = sum(1 << (head-i-1) for i in tape if i < head)
        r = sum(1 << (i-head-1) for i in tape if i > head)
        trace.append((state, l, int(head in tape), r))
        if (state, int(head in tape)) not in table:
            return trace
        assert len(trace) <= limit
        write, direction, state = table[state, int(head in tape)]
        (tape.add if write else tape.discard)(head)
        head += 1 if direction == 'R' else -1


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


def read_boundary(packets, q, size):
    """Read the state, tape and scanned bit without any source rules."""
    assert q in (0, 9)
    letters = [x[1] for x in packets if x[0] == 0 and x[4] == 0]
    assert len(letters) == size
    state = letters[0][1]
    roles = []
    for letter in letters:
        if letter != DUMMY:
            assert letter[:3] == ('broadcast', state, 0)
            roles.append(letter[3])
    left = roles.count('L')
    right = roles.count('R')
    assert roles == ['begin'] + ['L']*left + ['R']*right + ['end']
    return state, left, q//9, right


def check(table, states, left, bit, right, repeated=False):
    trace = source_trace(table, left, bit, right, 5 if repeated else 3)
    steps = len(trace) - 1
    answer = 2*trace[-1][3] + trace[-1][2]
    step = controller(table)
    roles = ['begin'] + ['L']*left + ['R']*right + ['end']
    row = [('broadcast', 0, 0, role) for role in roles]
    initial = len(row) if repeated else 1 << (len(row)-1).bit_length()
    row += [DUMMY] * (initial-len(row))
    packets = deque((0, letter, False, False, j) for letter in row for j in range(18))
    q = 9*bit
    size = initial << (3*steps + 1)
    elapsed = 0
    for j, expected in enumerate(trace):
        while elapsed < 496 * initial * (8**j - 1):
            q, out = step(q, packets.popleft())
            packets.extend(out)
            elapsed += 1
        assert read_boundary(packets, q, initial * 8**j) == expected

    # Cleanup must end before a further source observation would be due.
    limit = 496 * initial * (8**(steps + 1) - 1)
    while packets:
        q, out = step(q, packets.popleft())
        packets.extend(out)
        elapsed += 1
        assert elapsed < limit
    assert q == 17
    assert 496 * initial + elapsed == 856 * size + answer
    clock = elapsed if repeated else 496 * initial + elapsed
    gap = (18*clock + q) * scale(states) + 3
    decode = decode_repeated if repeated else decode_gap
    assert decode(gap) == answer
    return elapsed, answer


def check_rounding():
    cases = 0
    for length in range(10):
        for x in range(1 << length):
            bits = '1' * (length + 3) + '0' + format(x, f'0{length}b')[::-1][:length]
            count = int(bits[::-1], 2)
            assert count == ((2*x+1) << (length+3)) - 1
            initial = count + 2
            threshold = 496 * initial
            for t in (length + 5, length + 8, 64, 256):
                for v in (0, 1, x, (1 << t)-1, threshold-1, threshold, threshold+1):
                    if v >= 1 << t:
                        continue
                    m = 1712 * initial * 8**t + v - threshold
                    gap = (18*m + 17) * scale(t) + 3
                    assert decode_repeated(gap) == v
                    cases += 1
    print(f'Repeated input                 {cases} clock and rounding checks')


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--long', action='store_true',
                        help='also run the 505-million-step repeated input example')
    args = parser.parse_args()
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
    check_rounding()
    if args.long:
        # Erase the preamble of the empty word, then halt.
        strip = {(0, 1): (0, 'R', 0), (0, 0): (0, 'R', 1)}
        ticks, result = check(strip, 2, 0, 1, 7, repeated=True)
        assert result == 0 and ticks == 504884880
        print(f'Repeated input                 7 copies, result {result}, {ticks} packet updates')


if __name__ == '__main__':
    main()

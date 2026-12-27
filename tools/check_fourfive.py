"""Check the (4,5) universal machine using literal tape steps.

Build UTMs first. The Python side packs the register by finite differences,
checks the complete tape after each command and compares with a bit queue.
All test programs of length at most eight start with a deletion. Some are
deliberately outside the safe language accepted by the compiler.
"""

from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import subprocess


ROOT = Path(__file__).resolve().parents[1]
TABLE = '0RC3LA4LA1LA2LA_2LA3RB4RB1RB2RC_---3RD4RD2RC1RB_1LA3RD4RD3RA3LA'
SAMPLE = '434132222'


def lean(*args):
    return subprocess.check_output(
        ['lake', 'env', 'lean', '--run', 'tools/Table45.lean', *args], cwd=ROOT, text=True
    ).splitlines()


def check_sources():
    assert lean() == [TABLE, SAMPLE, 'Halt 426  Threes 11']
    assert lean(SAMPLE, '425') == ['Limit 425']
    assert lean(SAMPLE, '427') == ['Halt 426  Threes 11']
    for path in ('README.md', 'docs/FourFive.md'):
        text = (ROOT / path).read_text()
        assert TABLE in text and SAMPLE in text
        for state, row in zip('ABCD', TABLE.split('_')):
            actions = [row[i:i+3].replace('---', 'halt') for i in range(0, 15, 3)]
            assert '| ' + ' | '.join([state] + actions) + ' |' in text


def parse(table):
    actions = {}
    for q, row in zip('ABCD', table.split('_')):
        for i in range(5):
            x, direction, next_state = row[3*i:3*i+3]
            if x != '-':
                actions[q, i] = int(x), (1 if direction == 'R' else -1), next_state
    assert len(actions) == 19 and ('C', 0) not in actions
    return actions


ACTIONS = parse(TABLE)


def header(bits):
    """The rightmost bit is the last command, then differences to its left."""
    row = list(reversed(bits))
    packed = []
    while any(row):
        packed.append(3 + row[0])
        row = [a ^ b for a, b in zip(row, row[1:] + row[:1])]
    assert packed.pop() == 4
    return packed[::-1]


def expand(data):
    return ''.join('01' if x == 2 else '1' for x in data)


def trial(program, data, limit, gap=1):
    """Model the first bit and its pending shadow independently of the table."""
    memory = header(program)
    queue = expand(data)
    tape = [0] + memory + [1]*gap + [3] + data
    state, pos, time = 'A', 0, 0
    visits = {}
    gate = 0
    printed = 0
    for _ in range(limit):
        delete = program[0]
        program = program[1:] + program[:1]
        previous = gate
        stop = None
        if delete:
            if not queue:
                stop = 'empty'
            else:
                gate = int(queue[0] == '0')
                queue = queue[1:]
                gap += 1 - previous
        elif gate and queue == '1':
            stop = 'early'
        else:
            queue += '1' if gate else '01'
            printed += 1

        # A complete step visits at most one new cell beyond each end.
        for _ in range(2*len(tape)+6):
            if pos == len(tape):
                tape.append(0)
            assert 0 <= pos < len(tape)
            key = state, tape[pos]
            visits.setdefault(key, time)
            if key not in ACTIONS:
                assert stop and key == ('C', 0)
                if stop == 'empty':
                    length = gap + 1
                    assert tape[pos-2-gap:pos-1] == [3]*length and tape[pos-1] == 0
                    assert tape[pos-2-gap-1] in (0, 1, 2)
                return stop, time, visits, printed
            tape[pos], move, state = ACTIONS[key]
            pos += move
            time += 1
            if pos == 0 and state == 'A':
                break
        assert pos == 0 and state == 'A' and stop is None
        memory = header(program)
        j = 1 + len(memory) + gap
        assert tape[:j+1] == [0] + memory + [1]*gap + [3+gate]
        assert all(x in (1, 2) for x in tape[j+1:])
        assert '1'*gate + expand(tape[j+1:]) == queue
    return 'limit', time, visits, printed


def main():
    check_sources()
    assert header([1, 0, 1, 1]) == [4, 3, 4]
    kind, t, seen, n = trial([1, 0, 1, 1], [2]*4, 48)
    assert (kind, t, len(seen), n) == ('empty', 426, 20, 5)
    print(f'{SAMPLE}   {t} transitions   {len(seen)} entries   {n} appends')
    tally = Counter()
    steps = 0
    for size in (1, 2, 4, 8):
        for bits in product(range(2), repeat=size-1):
            for k in range(5):
                for data in product((1, 2), repeat=k):
                    tag, t, _, _ = trial([1, *bits], list(data), 48)
                    tally[tag] += 1
                    steps += t
    assert tally == dict(limit=2648, empty=1017, early=644) and steps == 5612951
    print(f'{sum(tally.values()):,} tapes   {steps:,} transitions   {dict(tally)}')
    # Exercise complete chunks with three final idle runs. Supply exactly
    # the number of bits the block consumes. An incomplete packet would
    # require the separate idle prefix used by the compiled programs.
    rng = Random(45)
    count = 0
    for size in (8, 16, 32, 64):
        for _ in range(32):
            p = [1] + [rng.randrange(2) for _ in range(size-4)] + [1]*3
            if sum(p) % 2:
                p[1] ^= 1
            data = []
            for _ in range(sum(p)//2):
                data.extend(rng.choice(([2], [1, 1])))
            tag, _, _, _ = trial(p, data, size, rng.randrange(1, 12))
            count += 1
            assert tag == "limit"
    print(f'{count} complete blocks with trailing deletions checked')


if __name__ == '__main__':
    main()

"""Finite tests for the thirteen-state binary machine.

Build UTMs first. Check the Lean table, bounded table search and examples,
then compare every sweep on short cyclic programs with a parity queue.
"""

from itertools import product
from pathlib import Path
from random import Random
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]
STATES = 'ABDFIJLMPUVWX'
TABLE = '0RB1RA_0RI1RB_1RJ1RD_0RU0LD_1RM1RA_0RP0LL_0LM1LL_1LF1LL_---1LL_0RA1RV_0RU1RW_0RD1RX_1RW0RU'
SAMPLE = '1000011110001'
CYCLIC = '111110101010101101101101'
S, T = '101', '0101'


def lean(*args):
    return subprocess.check_output(
        ['lake', 'env', 'lean', '--run', 'tools/Table13.lean', *args], cwd=ROOT, text=True
    ).splitlines()


def check_sources():
    assert lean() == [STATES, TABLE, SAMPLE, 'Halt 68', CYCLIC, 'Halt 1168']
    assert lean(SAMPLE, '67') == ['Limit 67']
    assert lean(CYCLIC, '1169') == ['Halt 1168']
    for path in ('README.md', 'docs/Binary13.md'):
        text = (ROOT / path).read_text()
        assert TABLE in text and SAMPLE in text
        for state, row in zip(STATES, TABLE.split('_')):
            assert f'| {state} | {row[:3].replace("---", "halt")} | {row[3:]} |' in text
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / 'find13'
        subprocess.run(['c++', '-O3', '-std=c++17', 'tools/find_binary13.cpp', '-o', exe],
                       cwd=ROOT, check=True)
        search = subprocess.run([exe], capture_output=True, check=True, text=True)
    lines = search.stdout.splitlines()
    assert len(set(lines)) == len(lines) == 17
    assert search.stderr.strip() == '118 tests, 80429 branch points, 17 tables'
    assert ' '.join(f'{q}={row}' for q, row in zip(STATES, TABLE.split('_'))) in lines
    print(search.stderr.strip())


def parse():
    actions = {}
    for q, row in zip(STATES, TABLE.split('_')):
        for b in (0, 1):
            x, d, state = row[3*b:3*b+3]
            if x != '-':
                actions[q, b] = int(x), (1 if d == 'R' else -1), state
    assert len(actions) == 25 and ('P', 0) not in actions
    return actions


ACTIONS = parse()


def support(bits, origin=0):
    return {i for i, b in enumerate(bits, origin) if b == '1'}


def simulate(word):
    tape = support(word)
    pos, q, visits = 0, 'L', set()
    for n in range(1201):
        key = q, int(pos in tape)
        visits.add(key)
        if key not in ACTIONS:
            assert len(visits) == 26 and key == ('P', 0)
            return n
        x, d, q = ACTIONS[key]
        (tape.add if x else tape.discard)(pos)
        pos += d
    raise AssertionError('Expected a halt')


def pack(cmds):
    """Finite differences of the reversed command word."""
    row = list(map(int, reversed(cmds)))
    result = []
    while row:
        result.append(row[0])
        row = [x ^ y for x, y in zip(row, row[1:])]
    return result[::-1]


def layout(register, gap, data):
    return ''.join('1' + str(b) for b in register) + '0' + '1'*gap + '0' + data


def sweeps(cmds, gap, data, count):
    """Compare the whole tape at each left turn, including newly written cells."""
    register = pack(cmds)
    tape = support(layout(register, gap, data))
    assert 0 in tape and ACTIONS['L', 1] == (1, -1, 'L')
    pos, q, steps = -1, 'L', 1
    for i in range(count):
        assert pos == -2*i - 1 and q == 'L' and pos not in tape
        new = [0]
        for x in register:
            new.append(new[-1] ^ x)
        register = new
        delete = int(cmds[i % len(cmds)])
        assert register[-1] == delete
        for _ in range(20*(len(register) + gap + len(data) + 10)):
            key = q, int(pos in tape)
            if key not in ACTIONS:
                assert delete and not data and q == 'P'
                origin = -2*(i+1)
                assert tape == support(layout(register, gap+1, ''), origin)
                assert pos == origin + 2*len(register) + gap + 3
                return steps, True
            x, d, q = ACTIONS[key]
            (tape.add if x else tape.discard)(pos)
            pos += d
            steps += 1
            if pos == -2*(i+1)-1 and q == 'L':
                break
        else:
            raise AssertionError((cmds, gap, data, q, pos))
        if delete:
            assert data
            gap += 1
            data = data[1:]
        else:
            data += T if data.count('0') % 2 else S
            assert data.count('0') % 2
        assert tape == support(layout(register, gap, data), pos+1)
    return steps, False


def programs():
    for length in (2, 4, 8):
        for suffix in product('01', repeat=length-1):
            cmds = '1' + ''.join(suffix)
            if '00' not in cmds:
                yield cmds


def check_sweeps():
    assert simulate(SAMPLE) == 68 and simulate(CYCLIC) == 1168
    assert layout(pack('10111111'), 2, '1101') == CYCLIC
    assert sweeps('10111111', 2, '1101', 17) == (1168, True)
    tests = steps = halts = 0
    for cmds in programs():
        for gap in (2, 5):
            for size in range(6):
                for w in product(('1', '01'), repeat=size):
                    n, halt = sweeps(cmds, gap, ''.join(w), 17)
                    tests += 1
                    steps += n
                    halts += int(halt)
    print(f'{tests} queue inputs, {halts} halts, {steps} transitions')


def check_blocks():
    expected = (S+T)*2
    for z in (False, True):
        # The three-bit lag complements the input prefix parity.
        cuts = [0, 1, 2, 3, 4, 5, 6, 7, 8 if z else 9, 10, 11, 12]
        out = []
        prev = 0
        for j in cuts:
            p = 1 ^ (expected[:j].count('0') % 2)
            out.append(S if prev ^ p else T)
            prev = p
        assert ''.join(out) == 2*expected + ((T+S+S+T) if z else expected)
    rng = Random(132)
    for _ in range(1000):
        xs = '101' + ''.join(rng.choices([S+T+S+T, T+S+S+T], k=18))
        queue, start, sig = xs, 0, 0
        for cut in sorted(rng.sample(range(1, len(xs)+1), 55)):
            queue = queue[cut-start:]
            tok = T if queue.count('0') % 2 else S
            sig ^= int(tok == S)
            assert sig == xs[:cut].count('0') % 2
            start = cut
            queue += tok
    print('Both block encodings and 55,000 sampled parities checked')


if __name__ == '__main__':
    check_sources()
    check_sweeps()
    check_blocks()

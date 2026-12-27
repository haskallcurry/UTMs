"""Cross-check the bounded search and the twenty-four Lean tables.

Run from the repository root after building UTMs. The search uses a
C++17 compiler. All other tests use only the Python standard library.
"""

from itertools import product
from pathlib import Path
import re
import subprocess
import tempfile

from check_binary14 import ROOT, TABLE
from check_routes14 import patch, run, search


def additions():
    for turn in ('1LV', '0RV', '1RV', '0RX', '1RX'):
        for leave in ('0LL', '0LM'):
            y = '1LC' if turn.endswith('X') else '0LC'
            yield TABLE | {'C': (turn, 'halt'), 'F': ('0RM', leave), 'Y': (y, '1RF')}
    for bit, dest in zip('01', 'VX'):
        yield TABLE | {
            'C': ('halt', '1L' + dest), 'F': ('1RY', '0LL'),
            'M': ('0RF', '1LL'), 'Y': (bit + 'RC', '1LF'),
        }


def render(table):
    return ' '.join((q + '=' + ''.join(table[q])).replace('halt', '---') for q in sorted(table))


def compare_sources(tables):
    expected = sorted(map(render, tables))
    assert len(set(expected)) == len(expected) == 24
    with tempfile.TemporaryDirectory() as d:
        executable = Path(d) / 'search'
        subprocess.run(['c++', '-O3', '-std=c++17', 'tools/find_boundary14.cpp', '-o', executable],
                       cwd=ROOT, check=True)
        result = subprocess.check_output([executable], text=True)
        assert sorted(result.splitlines()) == expected
    lean = subprocess.check_output(['lake', 'env', 'lean', '--run', 'tools/Tables14.lean'],
                                   cwd=ROOT, text=True)
    assert sorted(lean.splitlines()) == expected
    print('All 24 tables agree across C++, Lean and Python.')


def support(word, start=0):
    return {i for i, b in enumerate(word, start) if b == '1'}


def layout(memory, gap, data):
    return ''.join('1' + b for b in memory) + '0' + '1' * gap + '0' + data


def gap_at(table, pos, cells):
    tip = table['C'][1] == 'halt'
    p = pos if tip else pos - 2
    n = 0
    while p - n in cells:
        n += 1
    return n - (table['F'][0] == '1RY')


def costs(table):
    # Number of new pairs, extra turn time, extra empty-pop time,
    # and additional cost per double-zero crossing.
    if table['C'][1] == 'halt':
        turn = table['C'][0]
        return 1 + int(turn[0]), 4 if turn == '1LV' else 2, 2, 0
    if table['F'][0] == '1RY':
        return 1, 6, 1, 2
    assert table == TABLE
    return 1, 0, 0, 0


def check_sweeps(table, memory, gap, data, limit):
    """Match entire intermediate tapes and predict the number of moves."""
    rise, turn, end, extra = costs(table)
    cells = support(layout(memory, gap, data))
    path = enumerate(run(table, cells))
    steps, crosses = 1, 0
    for i in range(limit):
        carry, updated = 0, ''
        for bit in memory:
            carry ^= int(bit)
            updated += str(carry)
        memory = updated
        steps += 6 + 2 * (len(memory) + i)
        empty = carry and not data
        if empty:
            steps += gap + 2
        else:
            if carry:
                steps += 2 * gap + 3 + 2 * (data[0] == '0')
                gap += 1
                data = data[1:]
            else:
                crosses += 1 + data.startswith('0')
                steps += 2 * (gap + len(data)) + 9 - 2 * (not data)
                data += '01' if data.startswith('1') else '1'
            steps += 2 * (len(memory) + i + 1) + 1 + 2 * (not carry)
        count = i + 1
        delay = 2 * count * (count - int(bool(empty))) * (rise - 1) + count * turn + extra * crosses
        target = steps + delay + (end if empty else 0)
        for j, (q, pos, events, tape) in path:
            if j == target:
                break
        else:
            raise AssertionError(('early stop', steps, target))
        assert events == count
        if empty:
            assert q == 'C' and table[q][int(pos in tape)] == 'halt'
            assert gap_at(table, pos, tape) == gap + 1
            assert target <= 2 * steps
            return count, target, True
        offset = -2 * rise * count
        assert (q, pos) == ('L', offset - 1)
        assert tape == support(layout('0' * (rise * count) + memory, gap, data), offset)
    return limit, target, False


def examples(tables):
    later = list(additions())
    guide = (ROOT / 'docs/Binary14Boundary.md').read_text()
    rows = re.findall(r'^\| ((?:(?:[01][LR][A-Z]|halt) \| ){7})(\d+) \|$', guide, re.M)
    assert len(rows) == 12
    for word, gap in (('111010110110011', 10), ('1010111010101011011010', 7)):
        times = set()
        for table in tables:
            seen = set()
            for n, (q, pos, events, tape) in enumerate(run(table, support(word))):
                assert n < 1000
                seen.add((q, int(pos in tape)))
            assert q == 'C' and table[q][int(pos in tape)] == 'halt'
            assert gap_at(table, pos, tape) == gap
            assert events == (11 if gap == 10 else 7)
            times.add(n)
            if gap == 10:
                assert len(seen) == 28
                if table in later:
                    values, halt = rows[later.index(table)]
                    assert values.split(' | ')[:-1] == [*table['C'], *table['F'], table['M'][0], *table['Y']]
                    assert n == int(halt)
        print(f'{word}   halt times {sorted(times)}')


def words(a, b):
    for n in range(a, b+1):
        for bits in product('01', repeat=n):
            yield ''.join(bits)


def main():
    new = list(additions())
    tables = [patch(*v) for v in search()] + new
    compare_sources(tables)
    examples(tables)
    runs = sweeps = steps = halts = 0
    data = [s for s in words(0, 4) if not s or ('00' not in s and s[-1] == '1')]
    for args in product([TABLE] + new, words(1, 3), (1, 2), data):
        count, moves, stopped = check_sweeps(*args, 12)
        runs += 1
        sweeps += count
        steps += moves
        halts += stopped
    print(f'{runs:,} tapes   {sweeps:,} sweeps   {steps:,} transitions   {halts:,} halts')


if __name__ == '__main__':
    main()

"""Reproduce the local search and compare the twelve tables on real tapes."""

from itertools import product
import re

from check_binary14 import ROOT, TABLE


def patch(z, f, c):
    return TABLE | {'C': ('halt', c), 'F': (z, f)}


def run(table, ones, q='L'):
    """Yield the state before executing each instruction, including the halt."""
    x = events = 0
    ones = set(ones)
    while True:
        bit = int(x in ones)
        yield q, x, events, frozenset(ones)
        op = table[q][bit]
        if op == 'halt':
            return
        events += q == 'D' and not bit
        b, d, q = op
        (ones.add if b == '1' else ones.discard)(x)
        x += 1 if d == 'R' else -1


def trial(table, ones):
    # The input head is at 0. Return to L at -2 with cell 0 cleared.
    target = ('L', -2, 0, ones - {0})
    return any(s == target for _, s in zip(range(9), run(table, ones, 'F')))


def search():
    actions = [''.join(t) for t in product('01', 'LR', TABLE)]
    assert len(actions) == 56
    results = []
    for v in product(('0RC', '1RC'), actions, actions):
        table = patch(*v)
        if all(trial(table, cells) for cells in ({-1, 0}, {-1, 1}, {-1, 1, 2})):
            results.append(v)
    return results


def delay(v, a, b, z):
    _, f, c = v
    if c == '1RL' and f == '0LC':
        return 2 * (a + b)
    if c in ('1RL', '1LM'):
        return 2 * b
    if c == '1RM':
        return 2 * (b + z)
    assert c in ('1LL', '1LF')
    return 0


def compare(word, choices, limit=192):
    cells = {i for i, c in enumerate(word) if c == '1'}
    paths = [(v, enumerate(run(patch(*v), cells))) for v in choices]
    a = b = z = skip = seen = 0
    for n, s in zip(range(limit+1), run(TABLE, cells)):
        if n < skip:
            continue
        q, x, events, tape = s
        if events != seen:
            assert events == seen+1
            right = {i-x for i in tape if i > x}

        for v, path in paths:
            k = n + delay(v, a, b, z)
            for i, other in path:
                if i == k:
                    break
            else:
                raise AssertionError((word, v, n, k))
            if events != seen:
                assert other[2] == events and k <= 2*n
                assert {i-other[1] for i in other[3] if i > other[1]} == right
            if q == 'C' and v[0] == '1RC':
                assert x not in tape and x-1 not in tape
                assert other == (*s[:3], tape | {x-1})
            else:
                assert s == other, (word, v, n, k, s, other)
        seen = events
        if q == 'F':
            if x in tape:
                a += 1
                skip = n + 2
            elif x+1 in tape:
                b += 1
                z += x+2 not in tape
                skip = n + 4
        if q == 'C':
            assert all(next(path, None) is None for _, path in paths)
            return n, a, b, z


def main():
    choices = search()
    assert len(choices) == 12
    guide = (ROOT / 'docs/Binary14Routes.md').read_text()
    rows = re.findall(r'^\| ([01]RC) \| (0L.) \| (1..) \| .*? \| (\d+) \|$', guide, re.M)
    assert [r[:3] for r in rows] == choices
    viewer = (ROOT / 'tools/explore_binary14.html').read_text()
    assert set(re.findall(r'<option>(1[LR].)</option>', viewer)) == {c for _, _, c in choices}
    print('Local search   6,272 patches tested, 12 accepted')
    for word, counts in [('111010110110011', (640, 12, 2, 1)), ('1010111010101011011010', (429, 8, 1, 0))]:
        assert compare(word, choices, 700) == counts
        times = set()
        for v, row in zip(choices, rows):
            steps = counts[0] + delay(v, *counts[1:])
            times.add(steps)
            if counts[0] == 640:
                assert steps == int(row[-1])
                path = run(patch(*v), {i for i, c in enumerate(word) if c == '1'})
                seen = {(q, int(x in tape)) for q, x, _, tape in path}
                assert len(seen) == 28
        print(f'{word}   halt times {sorted(times)}')
    cases = 0
    for n in range(10):
        for bits in product('01', repeat=n):
            compare(''.join(bits), choices)
            cases += 1
    print(f'Compared {cases:,} short words on all twelve tables through 192 reference moves or halt')


if __name__ == '__main__':
    main()

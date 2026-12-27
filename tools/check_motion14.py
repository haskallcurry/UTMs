"""Cross-check head moves at three levels, without expanding the whole tape.

Run lake build tape14 first. Requires Python 3.9 or later and enabled
assertions. For complete byte images also run check_compact14.py --more.
"""
from collections import deque
from itertools import product

from check_binary14 import pack, sweep, tape
from check_compact14 import DUMMY, Program, controller
from check_output import source_trace
from check_runner import cli
from run_compact14 import Writes, zero_bits


def short_case(runs, bits, gap):
    """Run actual transitions from the leftmost 1, including the first sweep."""
    raw = ''.join('0'*k + '1' for k in runs)
    cells = tape(pack(raw), gap, bits)
    writes = Writes()
    n, z = len(bits), bits.count('0')
    for i in range(80):
        k = runs[i % len(runs)]
        if not bits:
            if k:
                return False  # A on an empty queue is outside the timing theorem.
            steps = 0
            for j in range(writes.ones+i+1):
                elapsed, halted = sweep(cells, 0 if j else -2*len(raw))
                steps += elapsed
                assert (halted is not None) == (j == writes.ones+i)
            assert steps == writes.head_moves(len(raw), gap, n, z)
            return True
        writes.add_run(int(bits[0]), k)
        bits = bits[1:] + ('01' if bits[0] == '1' else '1')*k
    return False


def short_programs():
    count = 0
    for m in range(1, 6):
        for runs in product(range(4), repeat=m):
            period = sum(runs)+m
            if period & (period-1) or sum(runs) > m:
                continue
            for n in range(5):
                for bs in product('01', repeat=n):
                    bits = ''.join(bs).replace('0', '01')
                    for gap in (2, 3, 7):
                        count += short_case(runs, bits, gap)
    assert count == 465
    print(f'{count} raw halting inputs agree with the transition table')


def scores(p):
    """Count runs backwards. A printed zero sees every subsequent push."""
    fixed = 0
    terms = []
    left = 100*p.H
    for i, k in p.build():
        left -= k
        term = k*left + k*(k+1)//2
        if i%2:
            fixed += term
        elif k >= 2048:
            column = (i//2-p.base) % p.R
            assert column % 2 == 0
            terms.append((column//2, term))
    assert left == 0
    return [fixed + sum(value for column, value in terms if code[column]) for code in p.codes]


def tick_by_tick(source, inputs):
    """Execute every packet operation, using no dictionary compression."""
    rows = source.split('_')
    table = {}
    for q, row in enumerate(rows):
        for b in range(2):
            bit, direction, dest = row[3*b:3*b+3]
            if bit != '-':
                table[q,b] = int(bit), direction, ord(dest)-ord('A')
    ids, delta, out = controller(len(rows), table)
    p = Program(delta, out)
    pairs = scores(p)
    zeros = zero_bits(p.packet(0))
    num = 0
    for left, bit, right in inputs:
        word = (bin(left)[2:] if left else '')+'@'+str(bit)+bin(right)[:1:-1]
        trace = source_trace(table, left, bit, right, 5)
        t = len(trace)-1
        y = trace[-1][2]+2*trace[-1][3]
        letters = [('broadcast', 0, 0, r) for r in ['begin']+['L']*left+['R']*right+['end']]
        s = 1 << (len(letters)-1).bit_length()
        letters += [DUMMY]*(s-len(letters))
        queue = deque(ids[x]+i for x in letters for i in range(4))
        q = 2*bit
        prior_zeros = total = k = 0
        # The number of ones per packet is constant. The number of
        # zeros depends on the shift. Count cross-packet pairs from
        # the number of zeros already produced.
        while queue:
            x = queue.popleft()
            queue.extend(out[x][q])
            q = (q+delta[x])%4
            total += pairs[x]+prior_zeros*100*p.H
            prior_zeros += (56+39*delta[x])*p.H
            k += 1
            assert k <= 102*s*8**t+y-27*s
        assert q == 3 and k == 102*s*8**t+y-27*s
        written = Writes(k*100*p.H, prior_zeros, total)
        assert s < p.H
        n = (624*s+78*bit)*p.H
        z = 4*s*zeros + 39*bit*p.H
        steps = written.head_moves(256*p.H, s+2, n, z)
        lines = cli('--compact', source, word, '--moves', t)
        assert lines[-2:] == [f'Answer  {y}', f'Target head moves  {steps}'], (source, word, lines)
        if t:
            assert cli('--compact', source, word, '--moves', t-1)[0].startswith('Still running')
        num += k
    print(f'{source} verified {num} individual packet updates on {len(inputs)} inputs')


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    short_programs()
    tick_by_tick('---1RA', [(0, 0, 0), (1, 1, 0), (3, 0, 6), (0, 1, 1), (2, 1, 3), (0, 1, 7)])
    tick_by_tick('0LB1LB_1LC1LC_0RD1RD_------', [(0, 0, 3), (3, 1, 5), (1, 0, 0)])


if __name__ == '__main__':
    main()

"""Run a packed compact tape at the cyclic bit queue level.

Needs Python 3.9 or later and enabled assertions. The only input to
the interpreter is the binary file. A gap of two ones selects the
decision decoder. It uses no source machine, counter
rules, lookup table or predicted number of steps. It decodes the program
and applies the binary queue rule, batching full periods of runs. See
docs/Binary14Compact.md for the batching conditions checked at runtime.
"""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from functools import cache
from pathlib import Path
import re


def guards(mask):
    return bytes(int(i & mask != mask) for i in range(256))


def commands(file):
    """The first missing even guard is the program delimiter."""
    program = bytearray()
    invalid = guards(0x55)
    while True:
        chunk = file.read(1 << 20)
        assert chunk, "missing program delimiter"
        end = chunk.translate(invalid).find(b'\x01')
        if end >= 0:
            program.extend(chunk[:end])
            file.seek(len(program))
            break
        program.extend(chunk)
    n = 4*len(program)
    assert n >= 8 and n & (n-1) == 0
    # Strip the guards, packing four odd bits per input byte.
    low = bytes(sum((x >> (2*i+1) & 1) << i for i in range(4)) for x in range(256))
    high = bytes(x << 4 for x in low)
    x = int.from_bytes(program[::2].translate(low), 'little')
    x |= int.from_bytes(program[1::2].translate(high), 'little')
    # Invert the transform from short to long blocks.
    w = 1
    while w < n:
        if w < 8:
            unit = {1: b'\x55', 2: b'\x33', 4: b'\x0f'}[w]
        else:
            unit = b'\xff'*(w//8) + b'\x00'*(w//8)
        mask = int.from_bytes(unit*(n//(8*len(unit))), 'little')
        x ^= (x >> w) & mask
        w *= 2
    # The extra leading bit preserves the exact number of commands.
    return bin(x | (1 << n))[:2:-1]


def runs(raw):
    """Yield the physical queue index and the length of each nonempty A run."""
    assert raw[-1] == '1'
    used = 0
    for hit in re.finditer('0+', raw):
        k = hit.end() - hit.start()
        yield hit.start()-used, k
        used += k


def load_data(file):
    """Return the number of gap ones and all complete payload bytes."""
    rest = file.read()
    assert rest and rest[0] & 1 == 0
    marker = 1
    while marker < 8*len(rest) and rest[marker//8] >> (marker % 8) & 1:
        marker += 1
    assert 3 <= marker < 8*len(rest)
    body = int.from_bytes(rest, 'little') >> (marker+1)
    n = body.bit_length()
    assert n % 8 == 0 and 1 <= 8*len(rest)-(marker+1)-n <= 8
    del rest
    data = body.to_bytes(n//8, 'little')
    del body
    assert 1 not in data.translate(guards(0xaa))
    return marker-1, data


class Queue:
    """FIFO of bit strings with byte-aligned fragment boundaries."""
    def __init__(self, data):
        self.size = 0
        self.parts = deque()
        self.put(data)

    def put(self, data):
        if data:
            self.parts.append(memoryview(data))
            self.size += len(data)

    def pop(self, n, lo, hi):
        """Remove n bytes, retaining only those needed for nonempty runs."""
        assert 0 <= lo < hi <= n <= self.size
        self.size -= n
        i = 0
        window = bytearray()
        while i < n:
            part = self.parts.popleft()
            end = i+len(part)
            if i < hi and lo < end:
                window.extend(part[max(0, lo-i):hi-i])
            if end > n:
                self.parts.appendleft(part[n-i:])
            i = end
        assert len(window) == hi-lo
        return window


@cache
def pulse(b, k):
    assert k % 8 == 0
    return b'\xaa'*(k//4) if b else b'\xff'*(k//8)


@dataclass
class Writes:
    """Track ones, zeros, and pairs of a zero followed later by a one."""
    ones: int = 0
    zeros: int = 0
    pairs: int = 0

    def append(self, group):
        self.pairs += group.pairs + self.zeros*group.ones
        self.ones += group.ones
        self.zeros += group.zeros

    def add_run(self, bit, k):
        # A run of k copies of 01 has 1+2+...+k ordered pairs.
        self.pairs += self.zeros*k + bit*(k*(k+1)//2)
        self.ones += k
        self.zeros += bit*k

    def head_moves(self, period, gap, cells, zeros):
        """Sum the costs of the outward and return scans, then queue sweeps."""
        pushes = self.ones
        pops = cells + self.zeros + self.ones
        events = pushes + pops + 1
        scans = events*(4*period+2*(events-1)+7) + 2*pushes - 2*period
        writing = pushes*(2*(gap+cells)+9) + pushes*(pushes-1) + 2*self.pairs
        reading = pops*(2*gap+3) + pops*(pops-1) + 2*zeros
        return scans + writing + reading + gap+pops+2


def zero_bits(data):
    if hasattr(int, 'bit_count'):
        return len(data)*8-int.from_bytes(data, 'little').bit_count()
    return sum(data.translate(bytes(8-bin(i).count('1') for i in range(256))))


class Period:
    """Keep long runs as branches. Group consecutive short runs.

    Short runs in these programs read 0 at even sites and 1 at odd
    sites. Check this on *every* period before reusing a group. No
    assumption about the queue is needed at sites with no A commands.
    """
    def __init__(self, raw):
        self.events = len(raw)
        self.bits = raw.count('1')
        assert self.bits % 8 == 0
        self.parts = []
        self.first = self.bits
        mask = bytearray()
        group = bytearray()
        written = Writes()
        tail = left = 0
        for i, k in runs(raw):
            self.first = min(self.first, i)
            pos = i//8 - self.first//8
            if len(mask) <= pos:
                mask.extend(bytes(pos+1-len(mask)))
            if k >= 2048:
                assert left == 0 and k % 8 == 0
                if group:
                    self.parts.append((bytes(group), written))
                    group.clear()
                    written = Writes()
                self.parts.append((pos, i%8, k))
                continue
            mask[pos] |= 1 << (i%8)
            # If b = 0 emit k ones, if b = 1 emit k copies of 01.
            written.add_run(i%2, k)
            if i%2:
                tail |= ((4**k-1)//3*2) << left
                left += 2*k
            else:
                tail |= ((1 << k)-1) << left
                left += k
            length, left = divmod(left, 8)
            group.extend((tail & ((1 << (8*length))-1)).to_bytes(length, 'little'))
            tail >>= 8*length
        assert left == 0 and mask
        if group:
            self.parts.append((bytes(group), written))
        self.lo = self.first//8
        self.hi = self.lo+len(mask)
        self.mask = int.from_bytes(mask, 'little')
        self.expected = int.from_bytes(bytes(b & 0xaa for b in mask), 'little')

    def advance(self, queue, writes):
        a = queue.pop(self.bits//8, self.lo, self.hi)
        assert int.from_bytes(a, 'little') & self.mask == self.expected
        for part in self.parts:
            if len(part) == 2:
                data, written = part
                queue.put(data)
                writes.append(written)
            else:
                pos, shift, k = part
                bit = a[pos] >> shift & 1
                queue.put(pulse(bit, k))
                writes.add_run(bit, k)

    def run(self, gap, data, limit, moves=False):
        q = Queue(data)
        writes = Writes()
        for t in range(limit+1):
            if 8*q.size < self.bits:
                # The remaining cells and the failed deletion must all
                # lie before the first A. This is the actual halt test.
                assert 8*q.size < self.first
                events = self.events*t+8*q.size+1
                pops = self.bits*t+8*q.size
                assert events == writes.ones+pops+1
                assert pops == 8*len(data)+writes.ones+writes.zeros
                result = t, events, gap+pops+1
                if moves:
                    steps = writes.head_moves(self.events, gap, 8*len(data), zero_bits(data))
                    return (*result, steps)
                return result
            if t < limit:
                self.advance(q, writes)
        return None


def read_answer(gap):
    """The same readout works for every compact source table."""
    n = gap-3
    if n % 3:
        s = n & -n
        n -= s
    else:
        s = 0
    clock = n // (n & -n) // 156 + 27*s
    return clock % (1 << max(0, clock.bit_length()-6))


def read_bit(gap):
    """The decision program ends with an even number of periods on a one."""
    n = gap-3
    return int(n // (n & -n) // 156 % 2 == 0)


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('file', type=Path)
    parser.add_argument('--limit', type=int, default=10000, help='maximum complete periods')
    parser.add_argument('--moves', action='store_true', help='also report individual head moves')
    args = parser.parse_args()
    if args.limit < 0:
        parser.error('the period limit must be nonnegative')
    with args.file.open('rb') as f:
        p = Period(commands(f))
        gap, data = load_data(f)
    print(f'{p.events} commands per period, {8*len(data)} data cells')
    decision = gap == 2
    result = p.run(gap, data, args.limit, args.moves)
    if result is None:
        print(f'Still running after {args.limit} complete periods.')
        return
    periods, events, gap = result[:3]
    print(f'Halt after {periods} full periods and the remaining deletions')
    print(f'Target D0 events  {events}')
    print(f'Target final gap  {gap}')
    if decision:
        print(f'Final scanned bit  {read_bit(gap)}')
    else:
        print(f'Answer  {read_answer(gap)}')
    if args.moves:
        print(f'Target head moves  {result[3]}')


if __name__ == '__main__':
    main()

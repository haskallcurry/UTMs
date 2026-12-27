"""Run a packed compact tape at the cyclic bit queue level.

Needs Python 3.9 or later and enabled assertions. The only input to
the interpreter is the binary file. A gap of two ones selects the
decision decoder. The interpreter decodes the program and applies the
binary queue rule, batching full periods of runs. No source machine,
counter rules, lookup table or predicted number of steps are required.
See docs/Binary14Dense.md for the conditions checked at runtime.
"""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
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


class Fragment:
    """Bits printed by a group of runs. Long runs are kept symbolically."""
    __slots__ = ('bits', 'written', 'length')

    def __init__(self, ops, mask):
        writes = Writes()
        bits = 0
        for offset, k in ops:
            b = (mask >> offset) & 1
            if len(ops) == 1:
                bits = None
            else:
                value = ((1 << (2*k))-1)//3*2 if b else (1 << k)-1
                bits |= value << (writes.ones+writes.zeros)
            writes.add_run(b, k)
        self.bits = bits
        self.written = writes
        self.length = writes.ones+writes.zeros

    def read(self, i, n):
        """Read n bits at local offset i, least significant bit first."""
        if self.bits is not None:
            return (self.bits >> i) & ((1 << n)-1)
        if self.written.zeros == 0:
            return (1 << n)-1
        # A run on 1 prints 01 repeatedly. Shift 0101... by the
        # parity of the fragment offset and mask to the requested width.
        pattern = ((1 << (2*((n+1)//2)))-1)//3
        return (pattern << (1-i%2)) & ((1 << n)-1)


class Block:
    """Exactly the input positions at which a group of runs can see a bit."""
    def __init__(self, ops):
        self.offset = ops[0][0]
        self.width = ops[-1][0]-self.offset+1
        self.ops = [(i-self.offset, k) for i, k in ops]
        self.mask = sum(1 << i for i, _ in self.ops)
        self.cache = {}

    def emit(self, bits):
        key = bits & self.mask
        word = self.cache.get(key)
        if word is None:
            word = self.cache[key] = Fragment(self.ops, key)
        return word


class Response:
    """All emitted data and physical timing for one distinct input."""
    def __init__(self, words):
        self.words = words
        self.written = Writes()
        for word in self.words:
            self.written.append(word.written)
        self.length = self.written.ones+self.written.zeros
        self.transitions = {}


class Period:
    """Memoize the effect of a period using only positions that can affect it.

    A full period consumes one bit per D. Its output depends only on
    the bits read by nonempty runs of A commands. Each complete group of
    that many input bits is represented by its response. A shorter tail
    is allowed only if none of its positions is read by an A command.
    """
    def __init__(self, raw):
        self.events = len(raw)
        self.bits = raw.count('1')
        assert self.bits % 8 == 0
        self.blocks = []
        self.responses = {}
        # Bound local integer operations. A long run gets a symbolic
        # fragment of its own. Neither cutoff affects the result.
        ops = []
        weight = 0
        for i, k in runs(raw):
            if ops and (i-ops[0][0] >= 4096 or weight+k > 8192):
                self.blocks.append(Block(ops))
                ops = []
                weight = 0
            ops.append((i, k))
            weight += k
        if ops:
            self.blocks.append(Block(ops))
        assert self.blocks
        self.first = self.blocks[0].offset

    def intern(self, words):
        # A block interns fragments by its exact masked input. Tuples
        # compare the resulting fragment identities, including order.
        key = tuple(words)
        r = self.responses.get(key)
        if r is None:
            r = self.responses[key] = Response(key)
        return r

    def initial(self, data, i):
        chunks = []
        for b in self.blocks:
            k = i+b.offset
            piece = data[k//8:(k+b.width+7)//8]
            chunks.append(b.emit(int.from_bytes(piece, 'little') >> (k%8)))
        return self.intern(chunks)

    def decode(self, response, start):
        """Take only the required bits, even across a fragment boundary."""
        chunks = []
        it = iter(response.words)
        word = next(it)
        pos = 0
        for b in self.blocks:
            x = start+b.offset
            assert x >= 0
            remaining = b.width
            value = 0
            while remaining:
                while x >= pos+word.length:
                    pos += word.length
                    word = next(it)
                size = min(remaining, pos+word.length-x)
                value |= word.read(x-pos, size) << (b.width-remaining)
                x += size
                remaining -= size
            chunks.append(b.emit(value))
        return self.intern(chunks)

    def advance(self, response, tail):
        # The tail precedes the first A. No live position in the first
        # new packet depends on the earlier contents of that tail.
        count, rest = divmod(tail+response.length, self.bits)
        assert rest < self.first, 'partial output reaches a nonempty run'
        more = tuple(self.decode(response, j*self.bits-tail) for j in range(count))
        response.transitions[tail] = rest, more
        return rest, more

    def run(self, gap, data, limit, moves=False):
        cells = 8*len(data)
        count, tail = divmod(cells, self.bits)
        assert tail < self.first, 'partial input reaches a nonempty run'
        view = memoryview(data)
        todo = deque(self.initial(view, i*self.bits) for i in range(count))
        writes = Writes()
        for t in range(limit+1):
            if not todo:
                # Only a short tail remains. All of its deletions and
                # the failed deletion precede the program's first A.
                events = self.events*t+tail+1
                pops = self.bits*t+tail
                assert events == writes.ones+pops+1
                assert pops == cells+writes.ones+writes.zeros
                result = t, events, gap+pops+1
                if moves:
                    steps = writes.head_moves(self.events, gap, cells, zero_bits(data))
                    return (*result, steps)
                return result
            if t == limit:
                return None
            response = todo.popleft()
            step = response.transitions.get(tail)
            if step is None:
                step = self.advance(response, tail)
            tail, more = step
            todo.extend(more)
            writes.append(response.written)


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

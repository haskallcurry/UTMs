# Polynomial-time simulation on the fourteen-state machine

Each of the [twelve binary tables](Binary14Routes.md) can simulate any
finite binary machine in polynomial time. This compiler preserves
halting, divergence and the bit under the source head at halt. For a
fixed source machine the input length is linear in the size of the
source tape. The time bound counts **moves of the physical head**.

The [numerical compiler](Binary14Compact.md) returns the whole binary
number starting at the source head. It expands the stacks into unary
and can take exponential time. The construction here keeps a separate
record for each bit. During simulation, the state, scanned bit and both
stacks survive in the [representation](../UTMs/Binary14/Poly/Run.lean).
At halt the cleanup saves only the scanned bit. A [reader watching the run](Binary14Readback.md)
can retain the entire last configuration, including both stacks.

For decision-only runs the [reduced compiler](Binary14Reduce.md)
can merge equivalent packet labels and export a complete binary file.
The [four-pass compiler](Binary14Solo.md) uses one packet per record
and includes the clock in those records.

## Try it

In this example A writes 1 on a 0, moves right and halts upon scanning
a 1. The input is `101` with the head on the middle bit. Enter a row
as the two actions on 0 and 1, use `---` for a halt and separate rows
with underscores. State A starts on the first bit unless `@` specifies
a different position.

```sh
lake --wfail build tape14
lake exe tape14 --poly 1RA--- 1@01 --run 1
lake exe tape14 --poly 1RA--- 1@01 --packets 1124 --moves
```

The [source runner](../UTMs/Binary14/Poly/Fast.lean) predicts the packet
count by running the source for up to one step. The [packet runner](../UTMs/Binary14/Poly/Packets.lean)
executes the four-position queue directly. Both give the same four
measurements. The optional last line counts individual transitions on
the [reference table](../README.md#machine).

```text
Halt after 1124 packet operations and cleanup
Target D0 events  38636049399809
Target final gap  23549976772611
Final scanned bit  1
Target head moves  3914685888831753698921963995
```

With a limit of 1123 the packet runner certifies that another operation
is possible. With `--run 0` the source runner gives the exact D0 count
for the next source checkpoint. Use `--observe 1` to recover the
configuration at that checkpoint or `--record 1` for the final tape
and numerical answer. A D0 event is a transition in state D
reading 0. A limit reached while running leaves the eventual outcome open.

Omit the limit flag to see the tape size. For one source state the
program alone is **8 GiB**. Even the shortest full input occupies
236,223,201,285 bits including the trailing blank. Neither runner has
to allocate that word. The [size proof](../UTMs/Binary14/Poly/Size.lean)
uses $H=2^s$ where $s$ depends only on the number of source states.
The cyclic program has $P=256H$ commands, stored in $2P$ binary cells.

## Linear space for the input

Let $m$ count the explicitly stored cells on both sides of the head,
including any explicitly represented blanks. The first row contains

* a header recording the source state, scanned bit and an initial parity of zero,
* $m$ stack records, each with a side and a bit, and
* $C=2^k$ clock cells where $k=\lceil\log_2(\max(1,m))\rceil$.

The [finite controller](../UTMs/Binary14/Poly/Machine.lean) uses four
packets per letter of this row. Each packet occupies $156H$ cells.
The input length in cells is exactly

$$
(512+624(m+C+1))H+5 \le 14P(m+1)+5.
$$

The physical machine starts on the leftmost 1 in L, with all other
cells beyond the word blank. The [encoder](../UTMs/Binary14/Poly/Effective.lean)
for a source word starting at its first bit is primitive recursive. It
copies a fixed block for each source bit after the first and follows
these with $C$ copies of the clock block.

## A row scan with two parity bits

The [four-position machine](Binary14Compact.md#four-positions) already
allows a packet to select its children using the counter on entry. The
new [scan](../UTMs/Binary14/Parity/Scan.lean) lets each letter signal a
bit. Its update sees the parity of all preceding signals and the parity
of the entire row. Either one or two new letters may be written.

1. At entry to a group of four packets, counter positions 0 and 2
   stand for false and true. A signal moves the position forward twice.
   This toggles the parity. A wrap leaves an extra packet. Every group
   remembers the parity on entry.
2. A second pass holds the counter fixed, distributing the final parity.
3. For each five-packet group the next pass decrements four times. This
   drops one packet and restores the counter. Every group now has four
   packets and knows both parities.
4. Four [growth passes](../UTMs/Binary14/Parity/Grow.lean) keep one-child
   groups at width four. Two-child groups increment four times per pass,
   returning the counter to its entry value and growing to width eight.

The header cancels the previous parity by signaling that same bit. The
remaining letters consequently start from zero. The [exact charge](../UTMs/Binary14/Parity/Execute.lean)
for a continuing scan from $N$ letters to $N'$ letters, with $a$ signals
after the header and incoming and outgoing bits $b,p$, satisfies

$$
K + 2p = 2b + 22N + 6N' + 2\lceil a/2\rceil.
$$

Here $K$ counts packet operations. In particular every continuing scan
takes an even number of operations, at most $36N$. The terms for the
intermediate parities cancel when adding several scans.

## Simulating a source move

The records are ordered newest first. Filtering by side gives each
source stack, nearest cell first. On a move, the first live record on
the destination side supplies the next bit. An empty stack supplies 0.
The chosen record becomes spent and the header inserts a new record
with the written bit on the opposite side. Spent records stay in place,
so there are exactly $m+j$ records after $j$ moves.

The difficulty is selecting just the first record with only parity
available. There are three sets of marks. Initially all clock cells are
marked, all records on the chosen side have a candidate mark, and all
records including spent ones have a size mark.

* A clock scan keeps the first, third and following odd marks. The
  incoming number of marks is a power of two. Its parity is odd
  precisely on the final scan, when a single mark remains.
* On each earlier clock scan, perform two more scans. Keep the odd
  candidate marks to preserve the first candidate. Keep the **even**
  size marks so their count rounds down.

After $k$ rounds at most one candidate remains. The [selection proof](../UTMs/Binary14/Poly/Pick.lean)
shows that this is the first live record if there was one. A size mark
survives exactly when the number of records equals the clock capacity.

The last clock scan leads to two more scans. The first reads the selected
bit by parity, spends the record and inserts the new one. The second
uses the surviving size mark, if any, to double the clock by splitting
every clock cell. It also resets the marks for the next source state.
The [one-step proof](../UTMs/Binary14/Poly/Step.lean) checks both tape
halves, blank extension, the new state, the clock and the exact cost.

For the cost of one move let $n$ be the current number of records,
$C$ the current capacity, $k=\log_2 C$, $N=n+C+1$, $L$ the destination
stack length and $x$ the newly scanned bit. Define $C'$ as the next
capacity. There are $3(k+1)$ scans. The [runner](../UTMs/Binary14/Poly/Cursor.lean)
adds the following amount to its accumulated count, deferring two
operations when $n=C$ until the next move or cleanup.

$$
28((3k+3)N+1) +
2\left(C+n+\sum_{i=1}^{k}\lceil L/2^i\rceil+x\right)+
6(1+C'-C).
$$

The clock terms sum to $C$. The rounded-down size counts telescope
because $\lceil a/2\rceil=a-\lfloor a/2\rfloor$. The remaining sum
counts the surviving candidates in successive rounds.

## Stopping and time bound

On a source halt, the [countdown](../UTMs/Binary14/Parity/Finish.lean)
replaces the four growth passes. Every remaining packet decrements
the counter. The first packet can insert one stationary operation,
chosen by the bit $d$ to return. Add $28N+2\lceil C/2\rceil+d-3$
and any deferred operations to obtain the total packet count $K$.
It is even exactly when $d=1$.

After $K$ complete periods, three counter units remain. The program
consumes these with $117H$ deletions and attempts a final deletion from
the empty queue. Each of the twelve tables halts in C reading 0. The
[output theorem](../UTMs/Binary14/Poly/Universal.lean) gives

$$
G=(156K+117)H+3, \qquad E=(256K+117)H+1.
$$

$G$ counts ones starting two cells left of the halted head and moving
left. $E$ counts D0 events through the halt. Remove all factors of two
from $G-3$ or $E-1$, then take the integer quotient by 156 or 256
respectively. Both give $K$ without knowing the source program.

For $t$ source moves before halt and $D=\lceil\log_2(\max(1,m+t))\rceil$,
the [time theorem](../UTMs/Binary14/Poly/Bound.lean) bounds the number
of individual head moves, including cleanup, on each table by

$$
150\left(336P(t+1)(D+1)(m+t+1)\right)^2.
$$

For a fixed source and $m\le t$ this is $O((t+1)^4\log^2(t+2))$.
The bound follows from the per-scan cost and a
[quadratic bound](../UTMs/Binary14/Poly/Cost.lean) on the tape sweeps
in terms of the number of input and executed packets. The
[prefix theorem](../UTMs/Binary14/Readback/Time.lean) also gives
this bound for reaching step $t$ on a nonterminating computation.

## Cross-checks

[Lean checks](../UTMs/Binary14/Poly/Example.lean) both runners on the
one-step leftward example `---1LA` with input `1`. Its numerical answer
is 2, so the final scanned bit is 0. The packet count is 287.

The larger example uses the reference table as its own source,
running on `111010110110011`. The source takes 640 steps and visits
all 28 entries. Lean checks the prediction of 459,498,145 packets,
126,305,888,467,878,412,289 D0 events and a final gap of
76,967,650,834,186,764,291 ones. The final bit is 0.

Run `python3 tools/check_poly14.py` after building `tape14`. It compares
the two Lean runners against a separate packet interpreter, checking
the source stacks and the exact measurements. Add `--long` to also
execute the entire self-simulation on the Lean packet queue.

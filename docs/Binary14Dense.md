# A compact tape that runs the fourteen-state machine on itself

The fourteen-state machine can simulate its own 640-step example from
a binary file of **207.5 MiB plus one byte**. The first 32 MiB hold the
program. The rest holds the initial queue, its delimiters and blank
padding. [Lean proves](../UTMs/Binary14/Dense/Decision.lean) that all
[twelve tables](Binary14Routes.md) preserve the simulated bit and
divergence on every such input. The [numerical version](../UTMs/Binary14/Dense/Effective.lean)
computes every partial recursive function.

## Reproduce the self-simulation

Use the reference table as the source, renaming L to A and the remaining
states to B through N. The 15-bit source tape visits [every entry of the
table](../UTMs/Binary14/Coverage.lean). The compiled tape starts in L on
the low bit of its first byte, with blank zeros on both sides.

```sh
lake --wfail build tape14
src=0LI1LA_0RC1RB_0RH1RB_---1LA_1RF1RE_0RD0LD_0RH1RG_1LE1RG_1LN1LA_0RB1RK_0RJ1RL_0RE1RM_1RL0RJ_0RJ1RF
lake exe tape14 --solo "$src" 111010110110011 --dense --export self.bin
python3 tools/run_compact14.py self.bin --limit 14000000 --moves
```

```text
134217728 commands per period, 1472200704 data cells
Halt after 13539169 full periods and the remaining deletions
Target D0 events  1817196563529729
Target final gap  1107354179862531
Final scanned bit  0
Target head moves  8616740408086220773694374544947
```

The file has 217,579,521 bytes and SHA-256
`239278c2b01bab8b485cec6fd5b7293a2ae9111a289a660768fa24c3ddf83b97`.
The [Python interpreter](../tools/run_compact14.py) reads only this
file. It accelerates the computation by batching operations on the bit
queue. The head move count is the time the reference transition table
would take on a single tape. D0 counts visits to D on 0, including
the final attempted deletion. The gap is a run of ones counted leftward
starting two cells left of the halted head.

Two other ways to reproduce the measurements avoid writing a file.

```sh
lake exe tape14 --solo "$src" 111010110110011 --dense --run 640
lake exe tape14 --solo "$src" 111010110110011 --dense --packets 13539169 --moves
```

The first command runs the source and computes the gap, event count and
answer. The second runs the four-position queue and also computes the head
move count. The kernel checks the [13,539,169 packet operations](../UTMs/Binary14/Solo/Example.lean)
via the source clock and [relates the two readings](../UTMs/Binary14/Dense/Example.lean)
to the scale. At the measured scale 19 the readings are the integers
above. The scale, hash, and exact head move total come from execution.
The [accuracy theorem](../UTMs/Binary14/Dense/Decision.lean) applies
to every result returned by the Lean packet runner.

## Smaller examples

Add `--dense` after the source tape to use [alphabet reduction](Binary14Reduce.md)
and store the resulting lookup table in bit planes. The three formats
use the same physical transition table. Here are the measurements on
`---1LA` and `1`. The source moves left once and stops on a 0 with
a 1 to its right.

| Mode | Program bytes | Total bytes | Periods | Output |
|:--|--:|--:|--:|:--|
| [`--compact`](Binary14Compact.md) | 524,288 | 1,882,113 | 1,580 | Number 2 |
| [`--poly`](Binary14Poly.md) | 4,194,304 | 14,417,921 | 287 | Bit 0 |
| [`--solo`](Binary14Solo.md) | 1,048,576 | 2,646,017 | 101 | Bit 0 |

```sh
lake exe tape14 --compact ---1LA 1 --dense --export two.bin
python3 tools/run_compact14.py two.bin --moves
```

```text
2097152 commands per period, 10862592 data cells
Halt after 1580 full periods and the remaining deletions
Target D0 events  3314458625
Target final gap  2020122629
Answer  2
Target head moves  28955789104514013841
```

Omit `--export FILE` to check the size first. Use a new file name.
The default size limit is 1024 MiB. An optional number after the file
name changes this limit. The numerical compiler expands the two source
stacks into unary. The two decision modes have [linear input length](../UTMs/Binary14/Dense/Decision.lean)
and [polynomial running time](../UTMs/Binary14/Dense/Modes.lean) for
a fixed source. For the live source tape reader use [`--poly` without
either compression option](Binary14Readback.md).

## One bit plane for each signal

Keep the [four-position queue rule](Binary14Compact.md#four-positions).
The number of labels $n$ determines $k=\lceil\log_2 n\rceil$ and
$D=2^k$. Each label has a number $x$ and a shift $\delta$ in
$\{-1,0,1\}$. An operation consumes a packet, advances a counter $q$
modulo four by $\delta$, and emits zero, one or two new packets.
The initial $q$ is stored in the length of the partial packet at the tail.

A [logical bit](../UTMs/Binary14/Dense/Stroke.lean) $b$ occupies the
physical pair $b1$. A stroke with parameters $a,c$ executes
$A^{2a}D\,A^cD$. Its logical output is $1^a0^c$ on a 0 and
$0^{2a+c}$ on a 1. In particular any fixed string can be printed from
a run of zeros. Start a new stroke at every occurrence of `01`.

The [signals](../UTMs/Binary14/Dense/Code.lean) for a child label are
its $k$ address bits followed by 0, eight control bits, and the complement
of the address including its extra bit. The first $4(\delta+1)$ control
bits are ones. Split this sequence into eight groups of widths

$$
k+2,\ 1,\ 1,\ 2,\ 1,\ 1,\ 1,\ k+1.
$$

Each of seven strips stores a table of children. Put the parent with
number $x$ in column $n-1-x$ and put zeros in unused columns. A
[bit plane](../UTMs/Binary14/Dense/Band.lean) contains one signal from
every column. Reading every $n$th bit of a group gives all its signals
for one parent. This lets a shift of just **one logical bit** select
the next column.

### Space for printing the next table

Let $J_g$ be the number of strokes needed to print strip $g$, with
$J_7=0$. Each strip has a leading and trailing zero stroke. Within
each of its eight groups, pack the concatenated planes into strokes
and add one zero stroke for a guard. This determines all seven counts
before choosing any guard lengths.

After each group $g$ of planes put $n+J_g$ zeros. Even after shifting
by $n-1$ bits, there are $1+J_g$ zeros at the positions the program
will use. One prints a fixed adjustment and the rest print a complete
strip. The [panel](../UTMs/Binary14/Dense/Window.lean) consists of all
eight groups with these guards. Reserve $n-1$ more positions after it.
The total and the number $I$ of ones across the seven strips determine
the [scale](../UTMs/Binary14/Dense/Shape.lean).

$$
P=(2k+18)n+\sum_{g=0}^6 J_g+n-1,\qquad
F=2^{\left\lceil\log_2\max\left(D,\left\lceil P/8\right\rceil,
\left\lceil(I+D)/10\right\rceil\right)\right\rceil}.
$$

Put $h=2F$ and $H=4F$. Start each strip with $8F-P$ zeros and end
it with the reserved $n-1$ zeros. Each strip has length $4h$. A full
packet occupies $156h$ logical bits or $156H$ physical cells. Its
panel ends at logical position $151h$ exclusive.

### Why the selected child is in place

The [address strokes](../UTMs/Binary14/Dense/Signal.lean) have weights
$2^{k-1},\ldots,1$ followed by 1. The first address emits $D+x$ bits.
The complement emits $2D-x$ at the end. The control weights are
$(14,10,5,10,7,3,12,17)h$ with an extra $h$ zeros at indices 2, 4,
6 and 7. These lengths place the strips at the positions used in the
[four-position construction](Binary14Compact.md#binary-lookup-by-shifting-the-output).

For child $t$ at counter position $q$ put $j=3+4t-q$.
The selected strip begins at $(30+39j)h+x$. Add the partial packet
of length $39qh$, skip the leading zeros and shift by $n-1-x$.
The [resulting offset](../UTMs/Binary14/Dense/Placement.lean) is

$$
39qh+(30+39j)h+x+(8F-P)+(n-1-x)
=156ht+151h-\text{panel length}.
$$

The address cancels, leaving the signals for the required child at
the correct position. The last address cancels the displacement in
the total output length as well.

The [two fixed adjustments](../UTMs/Binary14/Dense/Program.lean) have
lengths $4F-D$ and $10F-2D$. Put $\max(0,D-I)$ ones in the first
and the rest of the required $10F-D-I$ ones in the second.
The complete period costs $400F$ append commands and $624F$ deletions.
This is exactly $256H$ commands, a power of two as required by the
prefix-XOR reader. The stored program uses $512H$ physical cells.

### A uniform size guarantee

For the same rule table [Lean proves](../UTMs/Binary14/Dense/Size.lean)
that the stored program and payload each use **at most one sixteenth**
as many cells as in the earlier layout. The payload includes the partial
packet. The gap, delimiters and final blank are separate. A numerical
input may change which [initial gap formula](Binary14Compact.md) it
uses when $H$ changes.

The [stroke bound](../UTMs/Binary14/Dense/Runs.lean) charges at most
one stroke per `01` boundary plus one. Each parent uses at most five
strips. The two [address groups together](../UTMs/Binary14/Dense/Density.lean)
contribute at most $k+2$ ones per used strip and parent. Adding the
remaining controls gives [the bounds](../UTMs/Binary14/Dense/Space.lean)
$P\le (7k+54)n+125$ and $I\le (5k+59)n$. These bounds apply even
when no labels can be merged.

## How the file interpreter batches runs

The interpreter strips the guards and inverts the prefix-XOR transform.
Each nonempty run of A commands inspects one physical queue bit. Its
output is either all ones or alternating zeros and ones. The interpreter
groups nearby runs and caches their emissions by the exact bits at the
inspected positions. It can read a slice of a long alternating run from
its length and parity alone.

A full period consumes one bit per D. Only positions with a nonempty
A run affect what is appended. The interpreter stores each complete
packet by its ordered sequence of emissions, retaining the counts needed
for [exact head motion](Binary14Motion.md). It checks that every partial
tail is shorter than the position of the first A. This ensures that the
next packet can be decoded from the new output alone. If the check fails,
the interpreter rejects the input. When no full packets remain, the tail
drains entirely by deletions and the next attempted deletion halts.

Run `python3 tools/check_dense14.py` for direct bit-queue comparisons,
random four-position tables, byte comparisons on nine files, and
checks of both Lean runners. Add `--long` to reconstruct and compare
the complete self-simulation file and execute it through the halt.
These are independent [finite tests](../tools/check_dense14.py).
The [Lean proofs](../UTMs/Binary14/Dense/Run.lean) cover the compiled
inputs and the source and packet runners. The Python interpreter and
filesystem I/O are tested separately.

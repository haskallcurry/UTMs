# A compact compiler for the fourteen-state machine

The [same three transition tables](../README.md#machine) can run a
complete compiled example from a file of **115 MiB plus one byte**. For a
one-state source, 32 MiB holds the program and the rest holds the data,
markers and final blank. The [Lean proof](../UTMs/Binary14/Compact/Padding.lean)
covers every finite binary source machine and every starting configuration,
including programs that run forever.

For this example the [reduced compiler](Binary14Reduce.md) cuts the
program and queue sizes in half. The [packed layout](Binary14Dense.md)
fits the complete input into 1,882,113 bytes with `--dense`.

## Try it

From the repository root, build `tape14` and choose a new output file.

```sh
lake --wfail build tape14
lake exe tape14 --compact ---1LA 1 --export example.bin
python3 tools/run_compact14.py example.bin
```

The source has one state A. On 0 it halts. On 1 it preserves the 1 and
moves left. Starting on a single 1 it takes one step and halts on a 0.
The final cells starting at the head read `01`, least significant bit
first, so the answer is **2**.

```text
134217728 commands per period, 695205888 data cells
Halt after 1580 full periods and the remaining deletions
Target D0 events  212125351937
Target final gap  129287847941
Answer  2
```

The [Python interpreter](../tools/run_compact14.py) knows only the file.
It recovers the cyclic program, then operates directly on the packed
binary queue. Each period consumes 81,788,928 physical bits. The interpreter
[reuses groups of runs](Binary14Dense.md#how-the-file-interpreter-batches-runs)
with the same input bits. It represents long runs by their length and
repeated pattern. The final partial period reaches a deletion from
the empty queue. D0 counts how often the physical machine executes D on
0, including that final attempt. Each event takes many head movements.

The [Lean example](../UTMs/Binary14/Compact/Example.lean) proves the exact
file size, the count, the gap and the answer for all three variants. Two
commands reproduce the measurements without creating a file.

```sh
lake exe tape14 --compact ---1LA 1 --run 1
lake exe tape14 --read-compact 129287847941
```

The first command runs the source up to one step. The [bounded runner
theorem](../UTMs/Binary14/Compact/Run.lean) connects its prediction to
the actual transition table. The second command decodes the final run of
ones, counted leftward starting two cells left of the halted head.

To count [individual head moves](Binary14Motion.md), replace `--run 1`
with `--moves 1`, or add `--moves` to the Python command. Both report
118,602,810,486,822,039,202,253 moves. Lean [checks that integer in the
kernel](../UTMs/Binary14/Motion/Example.lean).

### Other inputs

A source row lists its actions on 0 and 1 in that order. Each action
specifies the new bit, direction and next state, or `---` to halt.
Separate rows with `_`. The start state is A. Place `@` just before
the scanned cell, or omit it to start at the first cell.

| Source | Tape | Answer | Full periods | File size in bytes |
|---|---|---:|---:|---:|
| `------` | `0` | 0 | 150 | 115,343,361 |
| `---1LA` | `1` | 2 | 1,580 | 120,455,169 |
| `1RA---` | `1@01` | 1 | 3,157 | 197,132,290 |

Run `lake exe tape14 --compact TABLE TAPE` to check the sizes first.
`--export FILE` creates a new file, refusing to overwrite an existing
one. The default 1024 MiB limit protects against accidental expansion
of a binary stack into a very long unary string. To choose another limit,
give a number of MiB after the file name. The exporter holds the program
in memory and streams the queue.

`--run LIMIT` counts source steps. The Python interpreter's `--limit`
counts whole periods of the decoded queue program and defaults to 10,000.
A limit reached while running leaves the eventual outcome open.

## What changed

The [first compiler](Binary14Output.md) used 18 counter positions and
unary addresses. Its one-state program took $2^{91}$ cells. The compact
compiler uses **four positions and binary addresses**, taking $2^{28}$
cells. Both constructions use the same physical queue rule. For each
integer $k$ in a cyclic list, remove the first bit and append

| Front bit | Appended bits |
|---|---|
| 0 | $1^k$ |
| 1 | $(01)^k$ |

A run of $k$ append commands A followed by one deletion D implements this
operation. The queue becomes empty only in the stopping phase on a valid
compiled computation.

### Four positions

Let $q$ range from 0 to 3. Every packet has a label $x$ and a fixed
shift $a(x)$ in $-1,0,1$. On consuming it, the [counter rule](../UTMs/Binary14/Compact/Table.lean)
chooses the next position and number of output packets by

$$
q'=(q+a(x))\bmod4,\qquad
m=1+\left\lfloor\frac{q+a(x)}4\right\rfloor.
$$

The labels of these $m$ packets may be arbitrary functions of $x,q$
and the output index $t$. A downward wrap emits nothing. An upward wrap
emits two packets. The remaining cases emit one.

The position is stored as a partial packet **at the tail of the queue**.
One unit is a quarter of a packet. Processing the head appends
$4+a(x)$ units. Thus the tail completes exactly $m$ packets, leaving
$q'$ units for the following step. All incomplete units can contain
arbitrary logical bits, since the useful area of a packet starts later
than the largest possible partial packet.

### Binary lookup by shifting the output

A logical bit $b$ occupies the physical pair $b1$. A run of length
$2w$ on the first bit prints either $w$ logical ones or $2w$ logical
zeros. A run on the second bit prints a fixed number of logical zeros.
This [length choice](../UTMs/Binary14/Compact/Build.lean) lets the
program place a table of output bits at a variable position.

Write $r=2^k$ for the number of addresses, $R$ for the logical row width
and $H=rR=2h$. A packet has $156h$ logical positions. Only the interval
$[149h,151h)$ can affect the output. It consists of $r$ rows split into
eight groups of $r/8$ rows. Signals appear in the first row of each
group, with each signal followed by its complement.

1. The [first address scan](../UTMs/Binary14/Compact/Address.lean)
   reads the $k$ bits of $x$ high bit first. The weights are
   $2^{k-1}R,\ldots,R$, followed by another $R$ on a fixed zero.
   This adds a displacement of $xR$ to the baseline length $H$.
   Reading the complementary address at the end cancels the displacement.
2. Eight [control signals](../UTMs/Binary14/Compact/Signals.lean) have
   weights $14,10,5,10,7,3,12,17$ in units of $h$. The first
   $4(a+1)$ signals are set. Between the groups the program prints seven
   [lookup regions](../UTMs/Binary14/Compact/Printer.lean) of $2r$ rows
   each. They come from a known zero interval of each input row.
3. For output $t$ set $j=3+4t-q$. The [schedule](../UTMs/Binary14/Compact/Schedule.lean)
   places the appropriate region at logical offset $(30+39j)h+xR$
   from the start of the new output. Adding the existing $39qh$ logical bits
   of partial packet puts row $r-x$ precisely at offset $149h$ of
   packet $t$. The following $r$ rows carry its signals.

The [region selection](../UTMs/Binary14/Compact/Lookup.lean) uses these
zero-based indices.

| Shift | $j=0$ | $j=1$ | $j=2$ | $j=3$ | $j=4$ |
|---:|---:|---:|---:|---:|---:|
| $-1$ | 1 | 4 | 6 | | |
| $0$ | 0 | 2 | 4 | 6 | |
| $+1$ | 0 | 2 | 3 | 5 | 6 |

The useful windows for different parents overlap. They still encode
independent answers. A column belongs to a unique group $g$. If its
signal is in region row $i$, the parent is $x=r+gr/8-i$. The shift
of that parent and the region index determine $j$, hence $q$ and $t$.
This is the [lookup proof](../UTMs/Binary14/Compact/Rows.lean).

### Five passes and the stopping phase

Each Genera Tag letter uses 21 possible tags. The two phase values
start at counter positions 0 and 2. Passing through odd positions lets
a tag serve two different roles. The [controller](../UTMs/Binary14/Compact/Controller.lean)
makes the total cost independent of block length.

| Pass | Short block | Long block |
|---|---:|---:|
| 1 | 4 | 5 |
| 2 | 5 | 4 |
| 3 | 5 | 5 |
| 4 | 6 | 6 |
| 5 | 7 | 7 |
| Total | 27 | 27 |

The last pass [writes the two children](../UTMs/Binary14/Compact/Generation.lean)
and transmits the phase to the next letter. The [source encoding](../UTMs/Binary14/Result/Source.lean)
uses three generations per source step. Each generation doubles the row
length, so $s$ letters take $27(s+2s+4s)=189s$ packet operations and
become $8s$ letters.

At a source halt a stop letter suppresses an increment. Subsequent
blocks are out of phase and emit only delays. A delay $d$ contributes
$4+d$ to a sum which also includes the counter position. Each update
reduces this sum by one until the queue has only three units remaining.
Markers on the right stack and the final scanned bit supply exactly the
extra cost needed for the answer. The [termination proof](../UTMs/Binary14/Compact/Finish.lean)
and [source count](../UTMs/Binary14/Compact/Source.lean) give, for
source time $t$ and answer $y$,

$$
p = 102s\,8^t + y - 27s,\qquad y < 2s\,8^t.
$$

Here $p$ counts complete packets. The [last three units](../UTMs/Binary14/Compact/Timed.lean)
take only deletion commands and end at the ordinary C0 halt.

## Exact sizes and output

For $n$ source states the number of labels is $5+21(2+20n)=47+420n$.
Round this up to a power of two $r=2^k$. Round $2k+11$ up to a power
of two $S$. Use $R=32S$ and $H=rR$. Each packet consumes $156H$
physical bits and executes $256H$ commands. The program occupies
$512H$ cells and grows on the order of $n\log(n+1)$.

Interpret each source half tape as a binary stack with the nearest bit
least significant. Round the sum of the two values plus two up to a
power of two $s$. For the initial scanned bit $b$ use the offset

$$
B=\begin{cases}
s & s<H,\\
27s\cdot156H & s\ge H.
\end{cases}
$$

The [input size](../UTMs/Binary14/Compact/Size.lean) in cells, including
the explicit final blank, is

$$
(512+624s+78b)H+B+5.
$$

At halt the [D0 count and gap length](../UTMs/Binary14/Compact/Measure.lean) are

$$
E=(256p+117)H+1,\qquad G=B+(4p+3)39H+3.
$$

To [read the answer](../UTMs/Binary14/Compact/Read.lean), put $m=G-3$.
If $m$ is divisible by 3, divide its odd part by 156, rounding down.
Otherwise the largest power of two dividing $m$ gives $s$. Divide the
odd part of $m-s$ by 156, round down and add $27s$. Either way the result
is $102s\,8^t+y$. Removing its top six binary digits leaves $y$. This
readout is primitive recursive and uses no source information.

## Checking the export

The [program writer](../UTMs/Binary14/Compact/ROM.lean) builds long
runs as integers and [transforms all pairs in parallel](../UTMs/Binary14/Compact/Transform.lean).
The [image](../UTMs/Binary14/Compact/Image.lean) shares repeated
pieces of the data. The [byte writer](../UTMs/Binary14/Compact/Bytes.lean)
packs the first cell into bit zero of the first byte. The head starts
there in state L. Continue from low to high bits, then take the next byte.

[`Compact.exported`](../UTMs/Binary14/Compact/Export.lean) proves
that unpacking the concatenation of the writes yields exactly the input
word followed by zero to seven blank cells.
[`Compact.file_universal`](../UTMs/Binary14/Compact/Padding.lean) proves
that executing the full bytes preserves both numerical output and
divergence. The proof covers the pure data written to the byte sink.
File I/O and the independent Python interpreter are tested separately.

```sh
lake exe tape14 --check
python3 tools/check_compact14.py --file example.bin
python3 tools/check_compact14.py --more
```

The [checker](../tools/check_compact14.py) reconstructs the complete
program and payload from an independent four-column output table.
It also tests 1,848 small counter cases at the physical bit level.
`--more` generates all three examples in temporary files and compares
the queue interpreter with both direct source execution and the Lean
runner. The single-step file has SHA-256 digest
`a0f63c8cb1f95d5f7babfe7c5ce34125805471e365bcf904a207d7647c5e6491`.

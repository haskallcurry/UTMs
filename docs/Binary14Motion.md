# Counting individual head moves

The [one-step compact example](Binary14Compact.md) executes
**118,602,810,486,822,039,202,253** transitions before reaching C on 0.
Each transition moves the head one cell. The missing instruction in C
costs zero. The [Lean proof](../UTMs/Binary14/Motion/Example.lean)
checks this exact integer on all three transition tables, both on
the specified input and on all the bits of the byte-aligned file.

```sh
lake exe tape14 --compact ---1LA 1 --moves 1
```

```text
Halt after 1 simulated step
Target D0 events  212125351937
Target final gap  129287847941
Answer  2
Target head moves  118602810486822039202253
```

The limit is in **source steps**. If the source is still running at
the limit, `--moves` gives the same report as `--run`. On a halt,
[`Motion.run_correct`](../UTMs/Binary14/Motion/Run.lean) proves that
the reported count takes the given variant from the first bit of the
input to a configuration where no further instruction is defined.

To check the count independently from the file, choose a new path and run

```sh
lake exe tape14 --compact ---1LA 1 --export example.bin
python3 tools/run_compact14.py example.bin --moves
```

The [Python program](../tools/run_compact14.py) gets the cyclic program
and the entire initial queue from the file. It records the output of each
run of append commands as it processes the queue. The Lean program
instead uses the source machine and the proof of the compiler.

## Timing one sweep

Cut the run at the point where the head is just left of the first program
pair in state L. This takes one transition from the initial configuration.
Let $P$ be the original number of pairs and let $i$ be the number of
commands already completed. The program now has $P+i$ pairs. Let $g$
be the current number of gap ones and $m$ the current queue length in
physical bits.

| Part of the sweep | Head moves |
|---|---:|
| Read the program | $2(P+i)+6$ |
| A on a nonempty queue | $2(g+m)+9$ |
| D removing a 1 | $2g+3$ |
| D removing a 0 | $2g+5$ |
| Return after A | $2(P+i)+5$ |
| Return after a successful D | $2(P+i)+3$ |
| D on an empty queue, through the halt | $g+2$ |

The last row has no return. A compact computation only attempts A when
the queue is nonempty. The proofs of the [program
scans](../UTMs/Binary14/Motion/Steps.lean) and [queue
operations](../UTMs/Binary14/Motion/Queue.lean) use the actual transition
table.

## Timing the entire run

Write $G$ for the initial gap length, $n$ for the initial queue length
and $z$ for the number of zeros initially in that queue. Concatenate all
the bits printed by A, in order. Let $A$ count their ones, $B$ their
zeros, and $W$ the number of pairs of positions where a 0 precedes a 1.
For example, the word `0101` has $W=3$.

Every append prints exactly one 1. Every bit is eventually deleted.
There are $d=n+A+B$ successful deletions and $e=A+d$ successful commands.
Each successful command and the final failed deletion visit D on 0 once,
giving $e+1$ D0 events.

The [total number of moves](../UTMs/Binary14/Motion/Halt.lean) is

$$
\begin{aligned}
N ={}& 1 \\
 &+ e(4P+7+2e)+2A \\
 &+ A(2(G+n)+8+A)+2W \\
 &+ d(2G+2+d)+2z \\
 &+ 2(P+e)+6+G+d+2.
\end{aligned}
$$

To see why $W$ appears, notice that a deletion increases the gap
and decreases the queue length by one, leaving $g+m$ unchanged.
Before append number $j$, starting at zero, $g+m$ is $G+n+j$ plus
the number of zeros printed by earlier appends. Each such zero costs
two extra moves in this sweep. Each zero also costs two extra moves
when it is deleted. A printed zero is always followed by the 1 in
its own append. Counting this pair includes the extra cost of deleting
that zero. The separate term $2z$ covers the original zeros.

For the example, $P=134217728$, $G=4$, $n=695205888$, $z=347471872$.
The 1,580 full periods write $A=82837504000$ ones and $B=45755138048$
zeros, with $2W=4802018748974464510400$. The remaining partial period
performs only deletions.

## Evaluating the formula

The evaluator keeps three [statistics](../UTMs/Binary14/Motion/Stats.lean)
for each string of emitted bits. Concatenation adds the counts and
adds $B_{\rm left} A_{\rm right}$ cross pairs to $W$. This makes it
possible to combine whole blocks without allocating their strings.

* Each packet label prints the same physical bits for all four counter
  positions. In a lookup region, a complemented signal is either
  `0111` or `1101`. The two words have equal size and bit counts.
  The first has two extra pairs. [Counting the signals by parent
  address](../UTMs/Binary14/Motion/Columns.lean) gives each region's
  contribution without printing the rows.
* The initial binary stacks are [loaded in
  runs](../UTMs/Binary14/Motion/Runs.lean). A [dictionary of shared
  words](../UTMs/Binary14/Motion/Phrase.lean) holds repeated groups of
  packets. Each pass [computes the result for all four incoming
  positions](../UTMs/Binary14/Motion/Transform.lean) on each group.
  The evaluator keeps the used cases, merges identical groups and
  splits two-child blocks at the end of the first child.
* A pass consumes every packet present at its start. The
  [batching proof](../UTMs/Binary14/Motion/Batch.lean) shows that the
  resulting statistics agree with single packet operations. When only
  zero delays remain, all remaining operations print the same string.
  Their total can be calculated directly.

The representation can still grow with the simulated computation.
The evaluator has no general promise of a small dictionary.

## Reproducing the tests

```sh
lake --wfail build tape14
python3 tools/check_motion14.py
python3 tools/check_compact14.py --more
```

The [first check](../tools/check_motion14.py) compares the formula
with 465 halting runs of the physical machine. It also executes
8,593,891 individual packet operations on nine compiled inputs and
checks the Lean evaluator. The [second check](../tools/check_compact14.py)
writes, compares and runs three complete tape images.

| Source | Tape | Answer | Head moves |
|---|---|---:|---:|
| `------` | `0` | 0 | 1,090,101,230,176,495,501,805 |
| `---1LA` | `1` | 2 | 118,602,810,486,822,039,202,253 |
| `1RA---` | `1@01` | 1 | 473,150,632,806,815,162,543,007 |

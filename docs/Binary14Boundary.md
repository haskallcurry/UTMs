# Twenty-four universal tables with one compiler

All 24 machines use 14 working states, two symbols and a single
two-way tape. **Ten halt in C reading 1. Fourteen halt in C reading
0.** They accept the same compiled files and return the same answer.
Each runs within twice the time of the [reference table](Binary14.md#table).

The first [twelve tables](Binary14Routes.md) change only the return
from a queue operation. The next twelve also change the left turn
at the start of each program scan. All 24 implement the same cyclic
queue rule. On reading a bit, run $k$ appends $1^k$ for a zero or
$(01)^k$ for a one.

Lean proves [distinctness and the unique halt](../UTMs/Binary14/Boundary/Machine.lean),
[functional universality](../UTMs/Binary14/Boundary/Universal.lean) and
[polynomial-time simulation](../UTMs/Binary14/Boundary/Polynomial.lean).
The proof covers every program and argument, including divergence.

## Try all 24

Open the [tape explorer](../tools/explore_binary14.html) and select
**End** on the default input `111010110110011`. Change **Route** and
**F reads 1**. The measured ten ones stay in the same place. The
halted head is at cell 18, 20 or 21. Lean [checks the individual
visits](../UTMs/Binary14/Boundary/Example.lean) to every state and
symbol on every table, including the halt, as well as the eleven
D0 events and the exact number of moves.

Each row below replaces seven entries of the [reference](Binary14.md#table).
The other 21 entries, including J0 = `1LD`, stay fixed. The last
column counts moves on the fifteen-bit input.

| C0 | C1 | F0 | F1 | M0 | Y0 | Y1 | Moves |
|---|---|---|---|---|---|---|---:|
| 1LV | halt | 0RM | 0LL | 1LY | 0LC | 1RF | 906 |
| 1LV | halt | 0RM | 0LM | 1LY | 0LC | 1RF | 906 |
| 0RV | halt | 0RM | 0LL | 1LY | 0LC | 1RF | 664 |
| 0RV | halt | 0RM | 0LM | 1LY | 0LC | 1RF | 664 |
| 1RV | halt | 0RM | 0LL | 1LY | 0LC | 1RF | 884 |
| 1RV | halt | 0RM | 0LM | 1LY | 0LC | 1RF | 884 |
| 0RX | halt | 0RM | 0LL | 1LY | 1LC | 1RF | 664 |
| 0RX | halt | 0RM | 0LM | 1LY | 1LC | 1RF | 664 |
| 1RX | halt | 0RM | 0LL | 1LY | 1LC | 1RF | 884 |
| 1RX | halt | 0RM | 0LM | 1LY | 1LC | 1RF | 884 |
| halt | 1LV | 1RY | 0LL | 0RF | 0RC | 1LF | 715 |
| halt | 1LX | 1RY | 0LL | 0RF | 1RC | 1LF | 715 |

## Why the same program works

The [ordinary machine](Binary14.md#1-the-bit-queue) adds a leading
pair `10` on each sweep. Each such pair encodes one zero. Adding
any number of leading zeros leaves the program's inclusive prefix XOR
unchanged on all the original bits.

The [new turns](../UTMs/Binary14/Boundary/Program.lean) add either
one or two pairs. The C0 actions `1LV`, `1RV` and `1RX` leave two.
In the last two rows the head visits the first guard of the program
twice. The turn leaves just one new pair. Both kinds of turn can
also cross the double zero at the end of the program.

On an empty deletion D writes 1 over the marker at the right end of
the gap. The next steps distinguish the two new kinds of halt.

* **Tip** uses F0 to reach M on the second blank. M writes a 1
  there and Y moves left to C on the old marker. Count consecutive
  ones from the scanned cell toward the left, including that cell.
* **Past** uses F0 to write an extra 1. Y moves right to C on the
  next blank beyond it. Count leftward from two cells left of the
  head, then subtract one.

The [queue proof](../UTMs/Binary14/Boundary/Queue.lean) handles
every nonempty queue with no adjacent zeros and ending in one.
It also covers both operations on the empty queue. D halts and
A appends a single 1. Falling off either end of the explicitly
stored tape supplies a blank.

The [sweep model](../UTMs/Binary14/Boundary/Sweep.lean) records just
the original program memory, the gap, the data and the D0 count.
Every sweep executes exactly one D0 transition, including the
unsuccessful deletion. The proof compares unbounded partial results
for [all such layouts](../UTMs/Binary14/Boundary/Compare.lean), with
any nonempty memory, any positive gap and any number of extra blank
cells after the data. The twelve original tables also have a stronger
[comparison on arbitrary tapes](../UTMs/Binary14/Routes/Universal.lean)
started in L.

## One output convention

Let $G$ denote the length measured on the reference machine. Let $n$
count ones leftward beginning two cells left of the halted head of
the chosen machine. On large compiled outputs the possible readings
are $G-2$ on Tip, $G$ on the first twelve and $G+1$ on Past.

On the [fixed inputs](Binary14Fixed.md) $G$ has remainder three
modulo four. Thus all tables give the same answer using only $n$.
Compute $4\lfloor(n-1)/4\rfloor+3$ and apply the [fixed
decoder](../UTMs/Binary14/Boundary/Universal.lean). Alternatively,
the same decoder of the D0 count works throughout.

On the [dense files](Binary14Dense.md) $G$ is odd and at least three.
If the scanned bit is one, use $n+2$. Otherwise round $n$ down to
the nearest odd integer. Then apply the ordinary dense decoder.
[Lean proves](../UTMs/Binary14/Boundary/Files.lean) the same
numerical output for every source configuration and the same final
scanned bit for the decision compilers. Both the input translator
and the decoder are independent of the selected table.

## Timing

Write $E$ for the total D0 count including the last sweep. Write $a$
for the number of A commands plus the number of those commands
starting with a nonempty queue whose front is zero. This counts the
two places that can require crossing a double zero.

| Route | Extra moves over the reference |
|---|---:|
| Tip 0RV, 0RX | $2E+2$ |
| Tip 1RV, 1RX | $2E^2+2$ |
| Tip 1LV | $2E^2+2E+2$ |
| Past 1LV, 1LX | $6E+1+2a$ |

The [extra pairs](../UTMs/Binary14/Boundary/Timing.lean) cost
$2E(E-1)$ moves over the whole run when two pairs are added
per sweep. Earlier pairs are crossed twice per successful sweep
and once on the final sweep. The [time comparison](../UTMs/Binary14/Boundary/Finish.lean)
bounds the total time by twice the original time. The same
[polynomial bounds](../UTMs/Binary14/Boundary/Polynomial.lean)
therefore cover the two dense decision compilers on all 24 tables.

## Reproducing the search

The [C++ search](../tools/find_boundary14.cpp) fixes 20 entries and
varies C0, C1, F0, F1, J0, M0, Y0 and Y1. Exactly one of C0 and C1 is
the halt, and each other slot has 56 choices. This gives
$2\cdot56^7=3{,}454{,}189{,}699{,}072$ assignments.

The 117 bounded tests include all valid nonempty data through seven
cells, the empty deletion, both suffix scanners, double-zero returns
and two left turns. The search branches on an unknown entry only when
a test needs it. A failure rules out every completion of the partial
table. There are 99,069 branch points and 24 fully specified survivors.
No survivor has an unused slot. This count is specific to the stated
search space and tests.

```sh
lake --wfail build
c++ -O3 -std=c++17 tools/find_boundary14.cpp -o /tmp/boundary14
/tmp/boundary14
lake env lean --run tools/Tables14.lean
python3 tools/check_boundary14.py
```

The [Python test](../tools/check_boundary14.py) compares the full
sets of tables printed by C++ and [Lean](../tools/Tables14.lean),
then checks both short examples. It independently computes 43,134
sweeps and compares all intermediate tape layouts, event counts
and transition counts for the reference and the twelve new tables.

The fixed reader adapts *Four binary Grill Tag walkers*
(`grill_walkers.md`). The adaptations share its
[CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/) license.

# Reading the simulated machine during a run

The [output compiler](Binary14Output.md) makes the entire computation
observable, even when it runs forever. To see the source at step $j$,
count occurrences of a single instruction in the
[fourteen-state table](Binary14.md#table). At the specified count the
physical tape determines the source state, the scanned bit and every
cell on both sides of the head. All three tables use the same rule.

## What to count

An event occurs when **D reads 0**. Count it just after executing
`1RF`. This includes the D0 that occurs inside an append. A command
can take many physical transitions, but [each successful command](../UTMs/Binary14/Queue.lean)
produces exactly one event.

For example, the small [429-transition program](Binary14.md#1-the-bit-queue)
executes seven commands. After a successful deletion the new queue is
already visible strictly to the right of the head in F.

| D0 count | Transitions so far | Command | Queue after deletion |
|---:|---:|:---|:---|
| 1 | 31 | Append | |
| 2 | 86 | Delete | `01` |
| 3 | 146 | Append | |
| 4 | 213 | Delete | `11` |
| 5 | 280 | Delete | `1` |
| 6 | 351 | Delete | Empty |
| 7 | 428 | Attempted deletion | Already empty |

One more transition takes the machine to its halt in C. This small
input illustrates the event counter directly. The formula below applies
to the compiled simulation of a binary machine.

## When to read

Let $s$ be the initial number of letters, including the header, trailer
and any padding. Let $C$ be the number of commands in one program period.
For a source with $n$ entries in its state enumeration the
[packet alphabet](../UTMs/Binary14/Result/Size.lean) has
$19+1448(2+20n)$ labels. Round this up to a power of two $r$, and take
the least power of two $J>2r+33$. The [word compiler](Binary14.md#2-a-cyclic-list-of-word-instructions)
uses $h=16rJ$, $2^z=256h$ and $C=2^{2z+2}$.

**Observe the initial tape at step zero. For source step $j>0$, read
immediately after the following number of D0 events.**

$$
E(s,j)=496s(8^j-1)C.
$$

A [packet operation](../UTMs/Binary14/Result/Clock.lean) consumes exactly
one program period, ending in a deletion. A generation doubles the row
length and costs 496 packet operations per starting letter. One source
step takes three generations, hence $496(s+2s+4s)=3472s$ operations.
The next step starts with $8s$ letters. Summing the geometric series gives
the [event formula](../UTMs/Binary14/Observe/Counts.lean).

If the source halts with $a$ letters in its current row and numerical
answer $y$, cleanup takes $1216a+y$ complete packet operations, where
$y<2a$. Draining the residual bits and detecting the empty queue take
at most $C+1$ more events. The [halt bound](../UTMs/Binary14/Observe/Last.lean)
puts this strictly before the next observation. Thus the count for a
source step is reached exactly when that source configuration exists.

## How to read

1. At time zero, skip the $2C$ program cells, delimiter, gap of ones and
   marker. At a positive observation, just take the cells strictly to the
   right of the head. [Discard trailing zeros](../UTMs/Binary14/Observe/Words.lean).
   A nonempty encoded queue ends in 1.
2. Split the queue into groups of $H=2^{z+2}$ cells. A group of ones
   represents 0 and a group of alternating `01` represents 1. Negating
   the first bit of each group suffices.
3. Split the result into [packets](../UTMs/Binary14/Observe/Packets.lean)
   of $18d$ bits, where $d=8h$. The remaining $qd$ bits determine the
   counter. At a source boundary $q=0$ means the source reads 0, and
   $q=9$ means it reads 1. In each complete packet count the zeros at
   offsets $140h+16i$ for $0\le i<r$. That is the label's zero-based index.
4. [Keep the first packet of each block](../UTMs/Binary14/Observe/Source.lean)
   and remove dummy letters. The header names the source state. The
   counts of left and right letters are the two binary stack numbers.
   Bit $i$ of each number is the cell $i+1$ places from the head on
   that side. This recovers the tape up to translation and blank padding.

## Lean statements

In `UTMs.Binary14.Observe`, [`counted_trace`](../UTMs/Binary14/Observe/Explicit.lean)
compares the result of the [D0 monitor](../UTMs/Binary14/Watch.lean) with
running the source for exactly $j$ transitions. The count is primitive
recursive and depends only on $n,s,j$. The reader is primitive recursive
for a primitively encodable state type. It uses the order of the source
states and has no need for the transition rules or earlier observations.

`counted_repeated` covers the [one-block input](Binary14Output.md#one-variable-block-count).
Here $s=k+2$ for $k$ repetitions. Include the extra source state and the
initial scan of $a+5$ steps for an input word of length $a$.

The [`full_trace` and `repeated_trace` theorems](../UTMs/Binary14/Observe/Trace.lean)
also give a common strictly increasing sequence of physical transition
times for all three variants. These observations use the return to the
program delimiter after each simulated step.

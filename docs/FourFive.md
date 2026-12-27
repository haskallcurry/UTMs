# A four-state, five-symbol universal Turing machine

**Nineteen instructions and one halt suffice.** On a two-way tape,
write a finite word using symbols 1 through 4 and fill every other cell
with 0. Start in state A on the blank immediately to its left. Read
each entry as write, move, next state. There is no transition out of
C on 0.

| State | 0 | 1 | 2 | 3 | 4 |
|:---:|:---:|:---:|:---:|:---:|:---:|
| A | 0RC | 3LA | 4LA | 1LA | 2LA |
| B | 2LA | 3RB | 4RB | 1RB | 2RC |
| C | halt | 3RD | 4RD | 2RC | 1RB |
| D | 1LA | 3RD | 4RD | 3RA | 3LA |

```text
0RC3LA4LA1LA2LA_2LA3RB4RB1RB2RC_---3RD4RD2RC1RB_1LA3RD4RD3RA3LA
```

[Lean checks the table and dimensions](../UTMs/FourFive/Machine.lean).
For every finite binary Turing machine and starting configuration the
[compiler](../UTMs/FourFive/Universal.lean) gives a finite input.
The two machines halt on exactly the same instances. On termination,
a function of a single run length returns the number under and to
the right of the simulated head, least significant bit first.

The [interpreter theorem](../UTMs/FourFive/Complete.lean) specializes
this to a fixed source interpreting Mathlib’s partial recursive codes.
The input and output maps are [primitive recursive](../UTMs/FourFive/Effective.lean).
Halting on finite words is recursively enumerable complete.

## Try a short input

```sh
lake --wfail build
lake env lean --run tools/Table45.lean 434132222 426
python3 tools/check_fourfive.py
```

The example visits every entry, including the halt, in 426 defined
transitions. The head finishes at the second blank following a run
of eleven threes. [Lean checks the exact final tape](../UTMs/FourFive/Example.lean).

```text
             register   gap   gate   queue
initial    [0]   434      1     3     2222
final       0    112    33333333333   0 [0]
```

This small example runs the cyclic integers 1, 0, 0 on the expanded
bit queue `01010101`. It demonstrates the table directly. The general
compiler for arbitrary binary machines produces much larger words.

## Three changes

The starting point is the table T45a' in
[a9lim’s System Z notes](https://github.com/a9lim/utmost/blob/04c93310501408ea6fff16cebfb2d1b1e67461bf/universality/grill/system-4x5.md).
Section 6.5 suggests exchanging the outputs of the two append operations.
With a particular interpretation of the digits, that exchange implements
[our binary queue](Binary14.md#1-the-bit-queue). The remaining change
handles the empty queue.

| Entry | T45a' | Here | Effect |
|---|---|---|---|
| A on 0 | 0RB | 0RC | Start with carry one and halt after an empty dequeue |
| B on 0 | 1LA | 2LA | A closed gate appends 2 |
| D on 0 | 2LA | 1LA | An open gate appends 1 |

The proof concerns the modified table. It leaves the universality
of T45a' itself open.

## A register with the first one removed

At the beginning of each sweep the word is a register in 3 and 4,
a positive gap of ones, a gate (3 or 4), then data in 1 and 2.
The head is on the blank before the register.

The symbols 1 and 2 represent low digits zero and one. Their high
forms are 3 and 4. A toggles low and high on the way left. On the
way right B and C read the high register digits with carries zero
and one. They write each new carry as a low digit, which A restores
to its high form on the return.

An ordinary register starting with carry zero computes inclusive
prefix XOR. With [the usual encoding](../UTMs/Grill13/Encoder.lean)
it emits a chosen cyclic string of commands of power-of-two length.
A nonzero register begins with zero or more zeros and a one. This
prefix never changes. Remove the whole prefix and begin with carry
one in C instead. [The scan proof](../UTMs/FourFive/Program.lean)
shows that the remaining digits and the outgoing carry are correct
on every sweep. A compiled program includes a deletion, so the register
before shortening is nonzero. Even an empty shortened register works.

For the example the commands are `1011`. Their encoded register is
`1101`. Removing the first one leaves `101`, written as `434`.

## Reading one bit and appending a word

A zero command appends. A one command deletes. The first low digit
of the gap turns an incoming C into D. The two possible arrivals at
the gate are therefore B for append and D for delete.

| Gate | Append | Delete |
|---|---|---|
| Closed (3) | Keep the gate and append 2 | Turn the old gate into a gap cell and promote the next data digit to the gate |
| Open (4) | Keep the gate and append 1, provided there is a following cell | Close the gate |

A data digit 1 stands for the bit string `1`. A 2 stands for `01`.
An open gate contributes one more `1` at the very front. Thus each
delete consumes exactly one bit. It leaves the gate open precisely
when that bit was zero. In particular, deleting the zero of `01` leaves
its one available for the next run.

For each cyclic integer $k$ use a deletion followed by $k$ appends.
The [gate operations](../UTMs/FourFive/Queue.lean) implement the
[bit rule](../UTMs/FourFive/Bit.lean)

$$
0\longmapsto 1^k,\qquad 1\longmapsto (01)^k.
$$

The binary machine appends before deleting. Moving the trailing
deletion of its program to the front gives this table's order.
The proof of `single_run` checks the resulting program rotation.

## The two ways to reach C on a blank

1. A deletion at a closed gate with no data places A on the first
   blank after the gate. A moves right to C on the next blank.
   [This is the intended halt](../UTMs/FourFive/Halt.lean).
2. An append at an open gate with no following data puts C on the
   first blank. For arbitrary words this can happen before the
   simulated bit queue is empty.

The second case is why the compiler matters. A full
[packet](../UTMs/FourFive/Packet.lean) ends with at least three
deletions. In the binary program every append has at least three
deletions after it, including the one ending its run. When a run
with an append begins, at least two more input bits remain beyond
the bit being processed. An open gate accounts for only one of
them. The following data cell therefore exists. The [block proof](../UTMs/FourFive/Chunk.lean)
establishes this for all full packets, even the last.

When the simulated packet queue becomes empty, a partial packet
representing the counter may remain. It fits strictly inside the
initial stretch of deletions. The machine consumes the whole remainder
and attempts one further deletion. This time the first case applies.

## The answer on the halted tape

The [dense layout](Binary14Dense.md) supplies a positive scale $h$
with $2h$ a power of two. Count all cells in the gap, gate and queue
together. Each append increases this count by one. Deleting a bit
preserves it. Each full packet adds exactly $200h$ cells.

Let $s$ be the padded initial row length, a power of two. Choose the
initial gap so that the initial count is $(54s+1)100h$. The proof
of `initial_span` shows there is room. For a source halting in $t$
steps with answer $y$, the [packet count](../UTMs/Binary14/Compact/Source.lean)
$k$ satisfies

$$
k+27s=102s\,8^t+y,\qquad 0\le y<2s\,8^t.
$$

At the final failed deletion the entire gap and gate are threes,
with only low digits or a blank to their left. Starting two cells
left of the halted head, count the consecutive threes going left.
Their number is

$$
N = (2(k+27s)+1)100h.
$$

The [decoder](../UTMs/FourFive/Read.lean) removes all factors of two
from $N$ and divides by 50, rounding down. This gives $v=k+27s$.
The answer is $v \bmod 2^{\lfloor\log_2 v\rfloor-5}$.
No knowledge of the source program or running time enters this readout.

## Checks

The [independent simulator](../tools/check_fourfive.py) compares
the table printed by Lean with this guide and the README. It constructs
registers by finite differences and checks the whole tape at each
sweep. It tests all deletion-first command strings of lengths 1, 2, 4
and 8 on compressed queues of up to four digits, with a limit of 48
sweeps. Among the 4,309 trials, 1,017 halt on empty deletion, 644
reach the other halt path and 2,648 reach the limit. The test also
checks 128 complete blocks with the compiler's trailing deletions.

The unbounded result is `UTMs.FourFive.functional_universality`.
Run `lake env lean tools/Check.lean` for its statement and axiom
dependencies and `lake check --paranoid` for independent proof replay.

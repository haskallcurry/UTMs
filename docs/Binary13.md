# Thirteen states and two symbols

The [simulation theorem](../UTMs/Binary13/Universal.lean) is about
ordinary halting on a single tape. The head begins in L on the first
bit of a finite word. The tape extends in both directions and is zero
outside that word. Every defined instruction writes one bit and moves
one cell.

```lean
theorem universal (c : Binary.Config Q) :
    Halts step (start (word M c)) ↔ Halts M.step c
```

Here `M` is any binary machine with a finite state list. Each source
step is simulated by a positive number of steps. On a source halt
the target performs finite cleanup. [One fixed program](../UTMs/Binary13/Complete.lean)
has an RE-complete halting set even when only the data is allowed to
vary. The reduction from each recursively enumerable predicate is
primitive recursive.

The layout is an existence construction with very large constants.
Lean chooses one device for each source machine. [Effective.lean](../UTMs/Binary13/Effective.lean)
proves that, for a fixed source, the finite input translator needs
only ordinary primitive recursive operations and fixed words. The
short examples below run the table directly.

## Table

Each row lists the actions on 0 and 1, in the order used by the
[Lean definition](../UTMs/Binary13/Machine.lean). The compact string
uses the same row order, including the gaps in the state names.

| State | 0 | 1 |
|:---:|:---:|:---:|
| A | 0RB | 1RA |
| B | 0RI | 1RB |
| D | 1RJ | 1RD |
| F | 0RU | 0LD |
| I | 1RM | 1RA |
| J | 0RP | 0LL |
| L | 0LM | 1LL |
| M | 1LF | 1LL |
| P | halt | 1LL |
| U | 0RA | 1RV |
| V | 0RU | 1RW |
| W | 0RD | 1RX |
| X | 1RW | 0RU |

```text
0RB1RA_0RI1RB_1RJ1RD_0RU0LD_1RM1RA_0RP0LL_0LM1LL_1LF1LL_---1LL_0RA1RV_0RU1RW_0RD1RX_1RW0RU
```

## The change that saves a state

The [fourteen-state machine](Binary14.md) selects an append using
the first bit. Carrying that choice all the way to the end of the
queue costs states. Here the choice can change during the walk.
States A and B keep the parity of the zeros. State I distinguishes
a data zero followed by a one from the blank end of the queue.
The two possible appends are

| Remaining queue | Token | Bits appended | Parity of appended zeros |
|---|---|---|---|
| Even number of zeros | S | `101` | odd |
| Odd number of zeros | T | `0101` | even |

Every append leaves the total number of zeros odd, including an
append to an empty queue. A deletion removes one physical bit,
or halts when the queue is empty. Successive zeros within the
data are forbidden and nonempty data must end in one. Each of the
tokens satisfies these conditions, and deleting any number of bits
preserves them.

The initial word consists of program pairs `1b`, a zero, at least
two ones, a zero marker and the queue. A deletion moves the marker
right and adds one to the gap. The program reader uses the prefix XOR
sweep from *Four binary Grill Tag walkers* (CC BY-SA 4.0).
[Program.lean](../UTMs/Binary13/Program.lean) proves that each sweep adds
a neutral pair at the left. On the way back, two adjacent zeros at
the end of the program need two ones immediately to their left.
Preceding every append by a deletion ensures this property. The
[queue sweeps](../UTMs/Binary13/Queue.lean) also cover the double
zero when the marker meets a data zero.

## Programming by parity samples

Use a cyclic sequence of groups. A group deletes $k>0$ bits and
then appends one token. Suppose the deleted word is $x$. Since the
queue began with odd zero parity, the group emits S precisely when
$x$ has an odd number of zeros.

Let $c_j$ be the cumulative number of bits deleted at the end of
group $j$. For any uninterrupted period, the parity of the number
of S tokens in the first $j$ outputs is exactly the zero parity of
the input prefix of length $c_j$. Thus choosing group lengths is
equivalent to choosing increasing sampling positions.
[Sampling.lean](../UTMs/Binary13/Sampling.lean) proves this equivalence
in the direction needed to program the machine. The program has
power-of-two command count and is loaded with the existing
[cyclic encoder](../UTMs/Grill13/Encoder.lean).

A useful example uses two four-token blocks with the same length
and total parity.

| Block | Tokens | Raw bits | Zero parity before raw positions 0 through 13 |
|---|---|---|---|
| Ordinary | STST | `10101011010101` | `00110011100110` |
| Marked | TSST | `01011011010101` | `01100011100110` |

The rows differ in prefix parity only at positions 1 and 3. This
lets one marked block change a chosen answer. To reproduce the
blocks themselves, begin with a three-bit unread prefix `101`.
Its odd parity complements the samples. In one ordinary block,
sample at the following raw offsets from its start.

```text
0 1 2 3   4 5 6 7   9 10 11 12     STST  STST  STST
0 1 2 3   4 5 6 7   8 10 11 12     STST  STST  TSST
```

[These twelve probes](../UTMs/Binary13/Pump.lean) regenerate three
blocks from one. The freedom to pack the probes into less than
half a period is essential to reading an extra bit of information.

## One programmable packet

One period consumes $L$ bits and produces $m$ tokens. A packet
contains exactly $m$ tokens, whose physical bit length can vary.
Group the tape into fourteen-bit blocks and then into slots of
$u=48w$ blocks. Write $U=14u$ for the slot length in bits.

* $L=2rU$ and $m=4(2ru+64w)$.
* $L+m=64w(27r+4)$ is the number of commands.
* Take $w$ a sufficiently large power of two and $27r+4=2^{18a+2}$
  with $r>300000w$. [Scale.lean](../UTMs/Binary13/Scale.lean)
  checks the divisibility and inequalities.

A packet has a left control field, a long common interior, and a
right control field. Replacing seven ordinary blocks by 28 copies
of S or T preserves token count and changes physical length by one
block. The left field uses this effect to shift the shared interior
by the address of the stored letter. The right field compensates,
and can also open or close a small additional displacement.

Each control token has [its own probe](../UTMs/Binary13/Query.lean).
At a fixed probe the letter address and the incoming displacement
select a block of the interior. Changing that block from ordinary to
marked flips precisely the desired answer. [Marks.lean](../UTMs/Binary13/Marks.lean)
separates all these choices. The common interior reproduces itself
from the clean parts of slots by the twelve probes above.

Every probe except the final one lies in the second half of a period.
If the unread prefix is longer by half a period, the probes sample
the first half of the same packet instead. A second copy of the
lookup data responds to this choice. The final cut is always at $L$.
Three bits before each relevant boundary the zero parity is odd.
This restores the same invariant for the next input. The proof
only requires the unread prefix to have the specified length and
parity when no probe touches its contents.

[Build.lean](../UTMs/Binary13/Build.lean) proves
`UTMs.Binary13.realizable` for every finite choice of letters, pulses
and update rule. Its [interface](../UTMs/Binary13/Device.lean)
also provides two special packet types.

* **Growth.** Each growing packet is one slot longer than $L$.
  A run of $r$ adds half a period and flips the half-period bit.
  If that bit was already set, the run emits an extra spare packet.
  In a run of $2r$, the relative probe slot advances through all
  $2r+1$ alignments. Only the final alignment exposes the marks
  that distinguish the spare from an ordinary blank.
  [Train.lean](../UTMs/Binary13/Train.lean) proves both cases.
* **Shutdown.** A drain packet is one slot shorter than $L$.
  At every alignment it produces the same drain packet. Each
  surviving period reduces the physical queue length by $U$.
  [Drain.lean](../UTMs/Binary13/Drain.lean) handles even a final
  period that starts consuming its own newly written tokens.
  Eventually a deletion must reach the empty queue.

## From packets to a Turing machine

Store the same letter at both ends of a record. Put $r$ blank
packets and any accumulated spares between them. To signal one,
the two ends open and close a small displacement. Only the blanks
between them see that displacement and become growers. On the next
pass their growth flips the half-period bit. The two endpoints
know their own signal, so each can reconstruct the parity of the
signals strictly before the record.

The final parity enters the next pass as its starting displacement.
Every record can now update its letter using both the prefix and the
total. A header train cancels that bit before the next operation.
[Broadcast.lean](../UTMs/Binary13/Broadcast.lean) proves this
six-pass scan for rows of arbitrary length.

**Insertion** uses a separate reserve of $2r$ blanks before the data.
Growing all of it yields the same number of blanks and one spare.
Repeat to accumulate $r$ temporary blanks, then a temporary left
end. The last release gives the reserve a new right boundary. The
old boundary becomes the new record's right end.
[Factory.lean](../UTMs/Binary13/Factory.lean) verifies each release.
A [timer](../UTMs/Binary13/Push.lean) at the end of the row uses
inclusive prefix XOR on ordinary records to count the required
repetitions. This keeps the finite control independent of $r$.

**Two parity scans give counts modulo four.** In the second scan
signal exactly at a marked record with an odd number of previous
marks. These signals count carries from the low bit.
[Modulo.lean](../UTMs/Binary13/Modulo.lean) proves that both prefix
and total counts agree with the [existing stack controller](Binary14Solo.md).
It keeps the two sides of the simulated tape as stacks. Repeatedly
retaining every fourth candidate selects the top of the requested
stack. A clock in the records controls the number of rounds.
[Stack.lean](../UTMs/Binary13/Stack.lean) and
[Universal.lean](../UTMs/Binary13/Universal.lean) put these scans
together and prove simulation on all source configurations.

## Reproduction

```sh
lake --wfail build
lake env lean tools/Check.lean
lake env lean --run tools/Table13.lean 1000011110001 68
lake env lean --run tools/Table13.lean 111110101010101101101101 1168
python3 tools/check_binary13.py
```

The [first example](../UTMs/Binary13/Example.lean) visits all 26
state and symbol pairs in 68 moves. The second runs the cyclic
program `10111111` with gap two and initial queue `1101`. Its two
appends write T and then S, the latter on an empty queue. It halts
after 1,168 moves.

The [bounded search](../tools/find_binary13.cpp) fixes 18 table
entries and chooses either P entry for the halt. Each remaining
entry has 52 possible instructions. The search covers
$2\cdot52^7=2{,}056{,}143{,}405{,}056$ assignments by branching
only at the first unassigned entry reached in a trial. It finds 17
tables satisfying its 118 local tests. The proof here concerns the
table printed above. Passing a finite search filter alone gives no
universality guarantee.

The [independent checker](../tools/check_binary13.py) compiles the
search with a C++17 compiler and compares the Lean table with the
documentation. It reconstructs the register by finite differences
and checks the complete tape at every left turn for 5,166 input
cases. It also tests the three-block construction and 55,000
parity samples. To replay the proof with the bundled independent
kernel checkers, use `lake check --paranoid` on a system supporting
Bubblewrap.

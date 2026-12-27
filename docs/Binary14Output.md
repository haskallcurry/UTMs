# How the fourteen-state machine returns a number

The [transition table](Binary14.md#table) is unchanged. The output
compiler uses the same bit queue, word instructions and 18-position
counter as the [halting compiler](Binary14.md). It changes the packet
program and the initial tape. The key observation is that every
successful deletion adds one cell to the gap between the program and
the queue. When the queue is empty, the length of this gap survives.

## What Lean proves

For a finite binary Turing machine $M$ and a finite configuration $c$,
take the source answer to be the binary number starting under the final
head and extending right, least significant bit first. Extra blank zeros
at the right make no difference. The
[simulation theorem](../UTMs/Binary14/Result/Universal.lean) in
`UTMs.Binary14.Result` is

```lean
theorem universal :
    (eval machine.step (Binary.input .L (inputWord M c))).map (fun t => decode t.tape) =
      (eval M.step c).map answer
```

This equality of partial values covers both divergence and termination
with a result. The target starts on the leftmost 1 of a finite binary
word surrounded by zeros. Its only undefined transition is C reading 0.
The [variant theorem](../UTMs/Binary14/Result/Variants.lean) applies the
same compiler and decoder to all three choices for F reading 1.

There is also a [single interpreter](../UTMs/Binary14/Result/Partrec.lean)
for all partial recursive functions. The theorem `shared_interpreter`
gives two fixed primitive recursive maps, shared by the three tables.

* `write i n` is a finite binary input beginning with 1. The index $i$
  selects a Mathlib partial recursive program and $n$ is its argument.
* `read G` is the answer. Its only argument $G$ is the length of a run of
  ones on the halted tape. Start **two cells left of the head** and count
  consecutive ones moving left.

The equality holds for all $i,n$. The theorem `functional_universality`
says that varying $i$ gives exactly the partial recursive functions.
The binary-machine compiler is an explicit Lean definition. The
existence of the two uniform maps uses Mathlib's existence theorems
for program codes and finite-alphabet encodings.

## Reading the answer

For the binary-machine compiler, recover the source answer in three steps.

1. Measure $G$ as above. Subtract 3 and remove every factor of two.
2. Divide the remaining odd number by 18, rounding down. Call the result $m$.
3. Drop the leading ten bits of $m$ in binary. The remaining bits give
   the source answer, with an empty word interpreted as zero.

The [decoder](../UTMs/Binary14/Result/Readout.lean) needs neither the
input word nor the source machine. The uniform interpreter then decodes
the fixed numeral format of the particular binary machine used to
evaluate Mathlib programs.

**Example.** A [four-state source](../UTMs/Binary14/Result/Example.lean)
writes a new low bit of 1 and stops on that bit, computing $2n+1$.
Start with bits `011` from left to right, representing 6. The answer is
`1011` from left to right on the source tape, representing 13.
The target clock for this example is

```text
m = 7,012,365 = 1101011000 0000000001101  (binary)
                fixed part   answer
```

Here $G=126222587\cdot 2^{93}+3$. The odd multiplier divided by 18
gives $m$ with remainder 17. Dropping the ten leading bits gives 13.
Lean proves the result by calculating the three source transitions and
applying the simulation theorem.

## Why the clock is readable

Use the [packet encoding](Binary14.md#3-an-eighteen-position-counter)
with $d=8h$ word sites per counter unit and $H$ physical bits per site.
Write $K=dH$, a power of two depending only on the source. Each packet
consumes $18K$ bits. Start the gap with $2+18K m_0$ ones to give the
clock an initial offset $m_0$.

At any packet boundary the gap has gained exactly $18K$ ones per packet
processed. The final counter value will be 17, leaving $17K$ bits of
an incomplete packet. Those bits are consumed by idle word instructions.
The final failed deletion turns the old marker into one more 1 and
stops on the second zero to its right. Thus, for $m$ equal to the initial
offset plus the total number of packet operations,

$$
G=(18m+17)K+3.
$$

Since $18m+17$ is odd, removing powers of two recovers it exactly.
See the [physical sweeps](../UTMs/Binary14/Result/Sweeps.lean) and
[packet invariant](../UTMs/Binary14/Result/Clock.lean). A packet operation
counts one application of the counter table. It can take many transitions
of the physical machine.

## A predictable cost for every generation

Use the [two-stack grammar](../UTMs/Binary/Grammar.lean). Write $L,R$
for the integers stored in the stacks on either side of the source head
and $b$ for the scanned bit. Start at the broadcast stage, with a header,
$L$ left letters, $R$ right letters and a trailer. Pad on the right with
dummy letters to the least power of two $S_0$ at least $L+R+2$.
The initial counter is $9b$. Choose $m_0=496S_0$.

The [packet table](../UTMs/Binary14/Result/Controller.lean) encodes each
letter in 18 or 19 packets. The extra packet comes from a forward wrap
when a width-one parent toggles the phase from 9 to 0. Assign it to
the second child. The first two passes of the next generation
[balance the costs](../UTMs/Binary14/Result/Balance.lean).

| Starting block | After pass 1 | After pass 2 | Packets consumed |
|---:|---:|---:|---:|
| 18 | 19 | 19 | 18 + 19 |
| 19 | 18 | 19 | 19 + 18 |

To grow or shrink a block, displace the counter by $+1$ or $-1$ on each
of its first 18 packets. Keeping the length uses displacement zero. The
counter returns to its starting position in all three cases.

The remaining 17 passes consume blocks of lengths 19 through 35 in order.
The last pass splits each block into the two prescribed children and
updates the phase. The [cost per letter](../UTMs/Binary14/Result/Generation.lean)
is exactly $37+19+20+\cdots+35=496$. Hence a row of $s$ letters becomes
one of $2s$ in $496s$ packet operations. Starting at $m_0$ ensures that
the clock at every generation boundary is exactly 496 times the row size.

A [continuing source step](../UTMs/Binary14/Result/Source.lean) takes
three generations. The broadcast distributes the bit under the head,
the reset restores phase zero, and the stack update exposes the next
scanned bit. These operations preserve the header at the front even
when dummy letters separate the meaningful letters.

## Adding the numerical answer at halt

For a halted source, one [last broadcast](../UTMs/Binary14/Result/SourceStop.lean)
produces a stop at the front followed by dummy letters. All blocks are
short. Each right-stack letter has marked its first child, so there are
exactly $R$ marks. The phase is still $9b$. Write $S$ for the size of
this final row. It is a power of two and $S\ge 2(L+R+2)$.

The first stop packet omits one increment. Every later packet of this
pass then sees a counter inconsistent with either ordinary phase and
prints a delay. A mark gives a delay of 2 on its first output. All other
delays are zero except the initial delay from the stop itself.

| Scanned bit $b$ | Counter after the pass | Number of delays | Initial delay |
|---:|---:|---:|---:|
| 0 | 17 | $19S-1$ | 18 |
| 1 | 8 | $19S$ | 10 |

For a queue of delays $a_i$ and counter $q$, consider
$E=q+\sum_i(18+a_i)$. A positive delay is replaced by one less.
A zero delay decrements the counter, reappearing only if the counter
did not wrap backward. Each operation reduces $E$ by exactly one.
The last deletion leaves $q=17$ and an empty queue, hence $E=17$.
The [drain proof](../UTMs/Binary14/Result/Delay.lean) and
[termination count](../UTMs/Binary14/Result/Terminal.lean) give
$342S+2R+b$ operations after the $18S$ operations of the stop pass.

Putting this together, the final clock is

$$
m = 496S + 18S + 342S + 2R + b = 856S + v, \qquad v=2R+b<S.
$$

Since $S$ is a power of two and 856 has ten binary digits, the low
bits encode exactly $v$. The [simulation proof](../UTMs/Binary14/Result/Simulation.lean)
also rules out a spurious target halt during an infinite source run.

## Connecting Mathlib programs to the table

1. Mathlib compiles a partial recursive program to a four-stack machine.
   Its [halted stack contents](../UTMs/Binary14/Result/Stack.lean)
   match the initial stack format for the output number. Projecting
   all four tracks identifies the output tape of the single-tape simulation.
2. The [binary translation](../UTMs/Binary14/Result/Post.lean) encodes
   each tape symbol by a fixed-length word of $k$ bits. The blank is all
   zeros. Reading the binary output as a natural number respects Mathlib's
   identification of tapes up to trailing blanks.
3. Split this number into [base-$2^k$ digits](../UTMs/Binary14/Result/Digits.lean).
   The [numeral decoder](../UTMs/Binary14/Result/Numeral.lean) ignores
   the bottom marker and accumulates the represented bits in order.
   It also handles zero.
4. Apply this construction to the universal partial recursive evaluator
   on a paired index and argument. The [input translation](../UTMs/Binary14/Result/Effective.lean)
   and [run-length decoder](../UTMs/Binary14/Result/Arithmetic.lean)
   are primitive recursive. Composing the translations gives the
   [interpreter](../UTMs/Binary14/Result/Partrec.lean).

## Checking the example

The full [input size](../UTMs/Binary14/Result/Size.lean) includes $514S_0$
packets for the gap offset and initial data, plus a partial packet for
the starting phase. Even for a one-state source the program pairs alone
take $2^{91}$ cells. The numerical example is therefore checked by
simulation at the packet level and by the unbounded Lean proof.

Run these commands from the repository root.

```sh
lake --wfail build
lake check --paranoid
python3 tools/check_binary14.py
python3 tools/check_output.py
```

The [physical tests](../tools/check_binary14.py) run short programs on the
actual table and measure the final gap when they halt. The
[packet tests](../tools/check_output.py) compare direct runs of binary
source machines with execution of their packet programs until the queue
empties. They include the 6-to-13 example, with 7,008,397 packet updates.
The Lean proof depends on neither script.

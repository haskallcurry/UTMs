# A fixed universal input with one variable count

All three fourteen-state machines use the same [three binary words](../UTMs/Binary14/Fixed/Words.lean)
$u,v,w$. Put $uv^kw$ on an otherwise blank tape and start in L on its
first 1. Only $k$ varies. The [Lean proof](../UTMs/Binary14/Fixed/Universal.lean)
establishes both functional universality and RE-completeness of halting
as a predicate of $k$.

**Six copies halt. Seven run forever.** Six is the smallest halting
count. The [proof of these examples](../UTMs/Binary14/Fixed/Example.lean)
uses a short calculation for the simulated machine and an invariant for
the infinite run. No time cutoff is involved.

## Try it

Run the following from the repository root. Both commands inspect the
same twelve physical cells, four cells before the first difference in this
part of the tape.

```sh
lake exe tape14 --fixed 6 5956690170476585198839656970452992:12
lake exe tape14 --fixed 7 5956690170476585198839656970452992:12
```

| Copies | Inner word | Twelve cells | Outcome |
|---:|:---:|:---:|---|
| 6 | `11` | `111111111111` | Halts |
| 7 | Empty | `111101010101` | Runs forever |

The window falls in the trailer for six copies and in the seventh
copy for seven. The [reader](../UTMs/Binary14/Fixed/Access.lean)
returns the same bits as the complete mathematical lists. Even the
six-copy tape contains 6,756,577,699,216,462,709,977,428,084,654,085
cells including the explicit trailing blank.

Use the [usual address names](Binary14Access.md#input-syntax) or
`copies` and `suffix` for the first cells after $u$ and $uv^k$ respectively.
A count of zero puts these two names at the same address.

Use `lake exe tape14 --fixed 6 --run 13` or `lake exe tape14 --fixed 7 --run 10`
to [check the outcomes](Binary14Run.md) using just the simulated steps.

## How the words are built

The outer machine runs the [output compiler](Binary14Output.md).
Its fixed source is a [reflection](../UTMs/Binary14/Fixed/Mirror.lean)
of the fourteen-state machine with one extra entry state. This entry
state belongs to the compiled program. The physical machine still has
14 working states and the same 27 defined transitions.

Reflection exchanges left and right in every source transition. This
puts the inner result to the right of the simulated head, where the
output compiler reads it. It also puts the variable stack on the left,
so the only repeated letter is the left-stack letter.

| Word | Contents | Cells |
|:---:|---|---:|
| $u$ | Program pairs, `0110` and header | $388\cdot 2^{101}+4$ |
| $v$ | One left-stack letter | $324\cdot 2^{101}$ |
| $w$ | Trailer, starting phase and one blank | $333\cdot 2^{101}+1$ |

The 15 source states give 437,315 packet labels. The program pairs
occupy $2^{107}$ cells. A letter consists of 18 packets of 18 units,
each unit occupying $2^{101}$ cells. The starting phase uses nine
more units. The [length theorem](../UTMs/Binary14/Fixed/Words.lean)
gives $(721+324k)2^{101}+5$ cells in total.

## What every count means

Factor $k+1=2^a(2n+1)$. Write $n$ in binary with the least significant
bit first. The inner fourteen-state machine starts in L on this word,
with zero represented by the empty word. The
[halting theorem](../UTMs/Binary14/Fixed/Halting.lean) says that the
outer machine halts exactly when this inner run halts.

The entry state begins on a 1. It clears that cell, then the $a$
low ones of $k$, and crosses the first zero. The remaining bits
represent $n$. The preamble takes $a+2$ simulated transitions. Doubling
$k$ and adding one preserves the halting answer since it adds one low
one. To reproduce the halting behavior of any finite word of numerical
value $n$, $k=2n$ suffices.

The [trace theorem](../UTMs/Binary14/Fixed/Trace.lean) recovers the inner
state, scanned bit and both half tapes after $j$ transitions. Count
the following number of occurrences of D reading 0 on the outer machine.

$$
496(k+2)(8^{a+2+j}-1)2^{106}.
$$

Apply `Fixed.inspect` to the tape just after that occurrence. The
decoder reverses the reflection. The count is reached exactly when
the inner configuration exists, including its final halted configuration.

For $k=6$, the preamble takes two steps and the inner word `11` halts
after eleven more. For $k=7$, the inner word is empty and the machine
reaches U scanning a blank with blank tape on its right and a blank
immediately to its left. Fourteen steps later these conditions hold
again, with four more cells on the left.

## Preserving numerical output

To preserve the original output run as well as halting, use
`--wrap` on a fourteen-state input word. If its length is $b$ and its
little-endian value is $n$, the [copy count](../UTMs/Binary14/Fixed/Count.lean)
is $2^{b+3}(2n+1)-1$. The extra low ones provide the time required by
the [rounding argument](Binary14Output.md#one-variable-block-count).
An explicit zero at the end of the word contributes to $b$ even though
the inner computation sees it as a blank.

```sh
lake exe tape14 --wrap 11 delimiter-8:20
lake exe tape14 --unwrap 316670867268673384717127835661752866152143910510526467
```

The first command gives 223 copies and prints `10101011011011111111`
across the program boundary. The second uses the
[proved final gap](../UTMs/Binary14/Fixed/Example.lean) for that input
and returns 1, the original run length for `11`. Use `--unwrap` on gaps
from `--wrap` inputs. Arbitrary copy counts have the halting and trace
guarantees above.

More generally, suppose the reflected source halts after $t$ steps
including the preamble. Let $y$ be the binary number under its final
head and to its right, low bit first. The
[exact gap formula](../UTMs/Binary14/Fixed/Gap.lean) for all copy counts is

$$
m = 1712(k+2)2^{3t}+y-496(k+2), \qquad G = (18m+17)2^{101}+3.
$$

On wrapped inputs the rounding decoder recovers $y$ from $G$.
Discard the low two bits of $y$ and count consecutive low ones to
recover the inner gap. `Fixed.self_simulation` shows equality of the
partial results, so divergence is preserved as well.

Applying this procedure to the numerical compiler's input for any
finite binary machine gives `Fixed.universal`. The copy count can
itself be too large to write in full. `Fixed.interpreter` connects the
same three words to Mathlib's program indices with primitive recursive
input and output maps.

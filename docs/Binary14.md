# A fourteen-state, two-symbol universal Turing machine

Start in L on the leftmost 1 of a finite input. The rest of the two-way
tape is blank (0). The [fixed table](../UTMs/Binary14/Machine.lean)
has 14 working states, 27 defined write-and-move instructions, and one
halt when C scans 0.

For each finite [binary Turing machine](../UTMs/Binary/Basic.lean) and
each finite starting configuration the [compiler](../UTMs/Binary14/Input.lean)
produces such an input. Lean proves that the two machines halt on exactly
the same instances. This guide describes the halting compiler. The
[output compiler](Binary14Output.md) uses the same machine and the same
first three layers. It controls the length of the final run of ones to
return the simulated machine's numerical answer.

The central idea is to use the **length** of an append operation to select
bits from a cyclic program. Two possible lengths suffice to implement a
lookup table. A small counter then lets the machine choose the two children
of any Genera Tag production.

## Table

Read each entry as write, move, next state. For example, on
a zero in A write zero, move right and enter B.

| State | 0 | 1 |
|:---:|:---:|:---:|
| A | 0RB | 1RA |
| B | 0RJ | 1RA |
| C | halt | 1LL |
| D | 1RF | 1RD |
| F | 0RC | 0LC |
| I | 0RJ | 1RI |
| J | 1LD | 1RI |
| L | 0LM | 1LL |
| M | 1LY | 1LL |
| U | 0RA | 1RV |
| V | 0RU | 1RW |
| W | 0RD | 1RX |
| X | 1RW | 0RU |
| Y | 0RU | 1RF |

This adapts the prefix-XOR reader and the queue walkers from *Four
binary Grill Tag walkers* (`grill_walkers.md`). The adaptations share
the source's [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/)
license. The queue here reads individual tape bits. That change leads to
a different production rule and a new compiler.

## 1. The bit queue

Write a nonempty list of nonnegative integers as the cyclic stream of commands
$A^{k_0}D A^{k_1}D\cdots$. The total command count must be a power of two.
An integer $k$ consumes the first bit and appends

$$
0\mapsto 1^k,\qquad 1\mapsto (01)^k.
$$

The [compiler](../UTMs/Binary14/Interpreter.lean) ensures that whenever the
queue becomes empty the next command is D, which halts. A nonempty queue
ends in 1 and has no adjacent zeros.

**Layout.** Encode A by 0 and D by 1. Pack the command string by the
recursion $E(b)=b$ for a single bit and
$E(uv)=E(u\mathbin{\mathrm{xor}}v)E(v)$ for equal halves. Write each
packed bit $b$ as $1b$. Follow these pairs by a delimiter 0, at least
two gap ones, a marker 0 and the uncompressed bit queue. All unspecified
cells are blank zeros. Start in L on the leftmost 1. Equivalently, start
in L on the delimiter. [Both starts](../UTMs/Binary14/Input.lean) reach
the same configuration just to the left of the first program pair.

**Example.** Use the cyclic integers $[1,1,0,0,0,0]$ and initial queue
`1`. The commands are `ADADDDDD`, encoded as `01011111` and packed as
`00100001`. The initial tape is

```text
1010111010101011 0 11 0 1 0
                 |    |
           delimiter  marker
```

The queue at the ends of the first four runs is `01`, `11`, `1`, then
empty. The fifth run begins with D. From the leftmost 1 the machine makes
[429 defined transitions](../UTMs/Binary14/Example.lean) before it reaches
C on a zero.

**[Reader](../UTMs/Binary14/Program.lean).** On the way left L and M traverse ones and isolated zeros.
On a double zero preceded by 1, M changes the left zero to 1, Y moves
right to F, F restores the zero and C returns left across the preceding
1. At the left blank region Y instead sees a third zero and starts U on
the 1 written by M. This adds a neutral leading pair 10. U, V, W and X
write inclusive prefix XOR on the data bits. U and W read the delimiter
and select A and D respectively. The last updated bit is the next
command, and the updated program encodes the rotated stream. See
[`scan_encode`](../UTMs/Grill13/Encoder.lean). Leading zero bits have
no effect on the commands.

**[Queue](../UTMs/Binary14/Queue.lean).** Both A and D cross the gap. D moves the marker one place to
the right. On a 1, F erases it and C returns via the old marker, now a
1. On a 0, F keeps it and C checks the next cell. It must be 1 unless
the queue was empty, in which case C halts.

A crosses the marker and enters B. If the front bit is 1, A and B continue
to the first two blanks. J writes 1 on the third blank. D, F and C move
this 1 back by one cell, giving 01. If the front bit is 0, B enters J
on the following 1. I and J scan the suffix, so J now writes on the
second blank. The same three instructions give 1. In both cases the
front bit is preserved. The appended words preserve the queue condition.
The head returns through the gap to the same delimiter after each defined
command. [The run lemma](../UTMs/Binary14/Runs.lean) combines $k$ appends
and one deletion, with any remaining commands and queue suffix.

## 2. A cyclic list of word instructions

For a bit word $w$, let $e(w)$ replace each 0 by 0 and each 1 by 11.
Use a cyclic list of $P$ words $w_j$, including empty words. Each step
reads and removes one bit. At site $j$ append

$$
0\mapsto 1^{2|w_j|},\qquad 1\mapsto e(w_j).
$$

Then advance one site modulo $P$. The system halts on the empty word.
Write $M=\sum_j |w_j|$. We will ensure $P+M$ is a power of two.

For $P+M=2^z$ set $H=2^{z+2}$. Represent a zero by $1^H$ and a one
by $(01)^{H/2}$. The [word compiler](../UTMs/Binary14/Words.lean) reserves
$H$ successive runs of the bit queue per site, grouped in pairs. Leave the
first $H/2-|w_j|$ pairs idle. In the remaining pairs, select the first
run for a zero in $w_j$ and the second for a one. Set the selected runs to
$H$ and all others to zero.

On the representation of zero all samples read 1 and each adds two
encoded ones. On the representation of one the samples read $w_j$.
A sample reading 0 adds one encoded zero. Thus both actions are correct.
An exhausted queue is tested at the start of a site by a run of zero.
The number of commands is $H(P+M)=2^{2z+2}$.

## 3. An eighteen-position counter

Consider a [queue of packets](../UTMs/Binary14/Counter.lean) drawn from an
arbitrary finite alphabet. Each packet $x$ has
a displacement $a(x)\in\{-1,0,1\}$. A step removes the first packet.
When the counter is $q\in\{0,\ldots,17\}$, put

$$
q'=(q+a(x))\bmod 18,\qquad
c=1+\left\lfloor\frac{q+a(x)}{18}\right\rfloor.
$$

Set the counter to $q'$ and append **any prescribed list of $c$ packets**
depending on $x$ and $q$. Thus only a forward wrap appends two packets
and only a backward wrap appends none. The empty queue halts.

Here is a compiler into the word instructions of section 2. Its main
purpose is to make the arbitrary lookup in the preceding paragraph
possible. The constants also arrange the power-of-two command count.

### Scales and sites

Number the packet labels starting at 0. Round the alphabet size up to a
power of two $r$. Choose the least power of two $J>2r+33$. Set

$$
g=rJ,\quad h=16g,\quad d=8h,\quad P=18d=144h.
$$

One packet occupies $P$ bit positions. The only sites with nonempty
instructions lie at positions $140h+16i$ for $0\le i<2r+33$.
Call these positions the sample sites. Their values encode the packet.
Other bits may have either value. The queue also has $qd$ extra bits
after its last packet. These bits occupy the beginning of a future packet, before its
first sample site, and are ignored. If there are no packets, these bits drain.

There are three kinds of sample sites, in the following order.

1. The first $r$ sites hold $x$ zeros then $r-x$ ones. Each instruction
   has $16J$ zero bits. Their combined output has length $h+16Jx$.
2. There are 17 sites holding a 1, with one control site between
   successive ones. Each of the 16 controls uses the instruction $0^h$.
   The first $8(a(x)+1)$ controls hold 0, the rest hold 1. Thus their
   combined output length is $16h+(a(x)+1)d$. The 17 sites holding 1
   print the fixed words constructed below.
3. The last $r$ sites complement the first $r$ values and have the same
   instructions. Their combined length is $2h-16Jx$.

### Lengths and positions of the fixed words

In units of $h$, the [lengths](../UTMs/Binary14/Schedule.lean) of the 17 fixed words are

```text
7 7 12 7 3 6 7 7 7 7 12 7 3 6 7 7 5
```

They sum to 117. The full output therefore has length $P+a(x)d$.
Together with the $qd$ bits already at the tail this creates exactly
$c$ packets and leaves $q'd$ extra bits.

For a zero address and all controls short, the 16 controls start at

```text
8 16 29 37 41 48 56 64 72 80 93 101 105 112 120 128
```

in units of $h$. In general, control $j$, numbered from zero, starts an
additional $16Jx+h\min(j,8(a(x)+1))$ bits later. The integer part
of its start in units of $h$, modulo 8, avoids 2, 3 and 4. Indeed the
listed residues repeat $0,0,5,5,1,0,0,0$ and the added integer part
is either 0 or $j$ modulo 8.

The required sample sites in this output are at offsets

$$
140h+16i-q d+tP,\qquad 0\le t<c.
$$

They fall within the first $16J$ bits of an interval starting at
$(4+8k)h$. Each control has length at most $2h$, with fractional
shift at most $h-16J$, so it misses every sample site. The initial
and final address outputs also miss them, since they occupy at most
$2h$ at either end. Every required bit thus lies in a fixed word.

### Programming the lookup

Each fixed word consists of tiles of 16 bits. Only the first bit of a
tile is ever requested. In a particular fixed word the offset of a
request in tiles, reduced modulo $g$, is

$$
i-Jx\pmod g.
$$

The [inverse calculation](../UTMs/Binary14/Lookup.lean) identifies both
$i$ and $x$, since $0\le i<J$, $0\le x<r$ and
$g=rJ$. Once $x$ is known the actual start of the fixed word is known.
The request position then determines $18t-q$, hence $q$ and $t$.
So distinct requests never conflict. Assign each requested bit the
value of sample $i$ of child $t$ in the prescribed lookup for $(x,q)$.

Every [tile](../UTMs/Binary14/Tiles.lean) is a concatenation of the atoms 0 and 11. Use four copies
of 11 and eight zeros in words 0, 1 and 4, numbering from zero. Use
three copies of 11 and ten zeros in the other words. In either case
place a 0 or 11 first as requested. The atoms give the word instruction
at that site by replacing each 11 atom by 1. For the three exceptional
words there are 12 atoms per tile and for the others 13. The exceptional
lengths sum to $17h$, so the 17 fixed words cost
$(12\cdot17+13\cdot100)g=94h$ instruction bits.
The controls and addresses cost $18h$ more. Thus $M=112h$ and
$P+M=256h$ is a power of two.

Lean checks the [control offsets](../UTMs/Binary14/Controls.lean) and
[output bits](../UTMs/Binary14/Output.lean) for all packets and counters.
The [packet reader](../UTMs/Binary14/Packet.lean) and
[simulation proof](../UTMs/Binary14/CounterCompiler.lean) then implement
the arbitrary table, starting at site zero. An incomplete final packet
cannot start another production.

## 4. Compiling Genera Tag

Use [the two-child form of Genera Tag](../UTMs/Genera/Basic.lean).
A generation reads symbols left to right with a phase bit. Each symbol
appends its two children chosen by this bit, then toggles the phase
if the symbol has width one. The final phase starts the next generation.
A designated stop symbol requests termination.

Represent phase false by counter 0 and true by 9. [Encode](../UTMs/Binary14/Expansion.lean) each
ordinary symbol $y$ by 18 packets. The packet labels record $y$, the
current block length $n$ and the index $j$ within the block. Each
generation takes 18 passes over the queue, for $n=18,\ldots,35$.

* On each pass the first 18 packets have displacement $+1$. The rest
  have displacement zero, with one exception on the final pass. Thus
  the first 18 packets together append 19 packets and preserve the
  starting counter. All other packets normally copy one packet each.
* For $n<35$, the new block has length $n+1$ and still represents $y$.
  Each packet can recover the phase at the start of the block by
  subtracting the known preceding displacements modulo 18. Hence it
  knows exactly which indices it must append, including the extra
  index at the forward wrap.
* For $n=35$ the 36 ordinary outputs form the two child blocks of
  length 18. If $y$ has width one, the last nine packets also have
  displacement $+1$. This toggles the counter between 0 and 9.
  Starting from 9 there is a second wrap on the very last packet.
  Its extra output is a spacer. Spacers occur only between blocks
  and have displacement zero. At a valid phase they copy themselves.

The [block proof](../UTMs/Binary14/BlockPass.lean) tracks the phase
through a pass. It can change at the end of a block on the final pass
and stays constant on earlier passes. After 18 passes the projected
queue is exactly [the next generation](../UTMs/Binary14/Generation.lean).

**[Stop](../UTMs/Binary14/Stop.lean).** On the first pass of a generation with one stop symbol,
change its first displacement from $+1$ to 0. That packet appends a
drain packet. Keep the other displacements unchanged. For any packet
index there are only two valid incoming counters, differing by 9.
At an invalid counter append only drain packets in the required
quantity. A spacer also does this outside phases 0 and 9.

The offset of $-1$ persists for the rest of the pass and for the
already produced ordinary prefix when it next reaches the front.
Each intact block in these passes has total displacement 18. Thus
the entire remaining ordinary queue becomes drain packets before a
drain packet needs to be processed. Every drain packet has displacement
$-1$ and appends only drain packets. Every 18 such steps remove one
packet, so [the queue empties in finite time](../UTMs/Binary14/Drain.lean).

## 5. From a binary Turing machine

Represent the two sides of the head by two binary integers, with
the nearest bit least significant on each side. The
[Genera Tag grammar](../UTMs/Binary/Grammar.lean) stores these as two
unary blocks between a header and trailer.
A continuing step takes three generations. The first
[updates the two stacks](../UTMs/Binary/Stacks.lean) and extracts the
next scanned bit as a parity. The second
[broadcasts this bit](../UTMs/Binary/Broadcast.lean), and the third
resets the phase. If the new instruction is undefined the second
generation instead produces exactly one stop symbol together with dummy
symbols. An already halted source starts on the empty queue.

The alphabets and program depend only on the source machine. The
initial queue depends on its configuration. The
[simulation theorem](../UTMs/Binary14/Universal.lean) composes the
three levels. Each continuing source step takes a finite positive
number of transitions of the fixed table. Every source halt leads to
the unique undefined transition, possibly after finite cleanup.
This proves both directions of the halting equivalence.

### Size of the input

Let $s$ be the length of the source state enumeration. The grammar uses
$2+20s$ letters. The packet table has $2+36^2(2+20s)$ entries in its
alphabet, including unused combinations of block length and index.
With $r,J,h$ as above, put $2^z=256h$. The program contains
$2^{2z+2}$ commands, each represented by two cells. Even for $s=1$
we have $r=2^{15}$, $J=2^{17}$ and $z=44$, so the program pairs alone
occupy $2^{91}$ cells.
The [four-position compiler](Binary14Compact.md) reduces this to
$2^{28}$ cells and supports full binary export.

For a running source with stack values $l$ and $r'$ the initial data
takes another $18(l+r'+2)PH$ cells. For a halted source it is empty.
The [size proof](../UTMs/Binary14/Size.lean) counts five more cells for
the delimiter, gap, marker and explicit trailing blank.

### Fixed programs and a single repetition count

[Mathlib's partial recursive programs](../UTMs/Computability/Partrec.lean)
supply a fixed finite source recognizing a universal recursively enumerable
predicate. For each fixed source and start state the input translation
is primitive recursive. Thus [one program](../UTMs/Binary14/Completeness.lean)
has a recursively enumerable complete halting set.

One more entry state in the **source** lets it start on a blank just left
of its input and move right. Its initial state and scanned bit are now
fixed. Its left stack is empty and its right stack is a number $n$.
Consequently the only variable part of the compiled tape is a block
repeated $n$ times. The [repetition theorem](../UTMs/Binary14/Repetition.lean)
proves that three fixed binary strings $u,v,w$ exist, $u$ starts with 1,
$v$ is nonempty, and halting of the same 14-state machine on $uv^nw$
is RE-complete as a predicate of $n$.


## 6. Reproducing the search

The starting point was the 15-state reference machine in the supplied
walker notes. Deleting G leaves two incoming edges to redirect and removes
the only halt. Here are all changes to the surviving rows for the machine
above. Each pair of instructions is in read-0, read-1 order.

| State | Before | After |
|:---:|:---:|:---:|
| B | `0RC 1RA` | `0RJ 1RA` |
| C | `1LJ 1LL` | `--- 1LL` |
| F | `1RG 0RI` | `0RC 0LC` |
| J | `1LL 1RI` | `1LD 1RI` |
| Y | `0RU 1RG` | `0RU 1RF` |

The [C++ search](../tools/find_binary14.cpp) reproduces a bounded part
of the search. From the repository root, run

```sh
g++ -std=c++17 -O3 tools/find_binary14.cpp -o /tmp/find_binary14
/tmp/find_binary14 --all
```

The two redirections are free. The other editable entries are A0, B0,
C0, D0, F1, I0 and J0. Among all editable entries choose one halt.
Allow at most three further changes to the seven listed entries.
Whenever a test first reaches an unassigned entry, branch over all its
permitted values. A failed trace rules out every completion of that branch.

Each test starts in L on the delimiter and allows up to 96 transitions
within a 64-cell window. For nonempty data it checks the first return to
the delimiter in L, the updated program and the complete tape. D must pop
one physical bit and A must append a valid nonempty word of at most three
bits depending only on the front bit. D must halt on empty data.
The 1,050 tests include every four-bit memory, gaps of two and five,
and every valid nonempty queue up to length six.

The search reports only tables whose editable entries all occur in
the tests. Three have the conditional append rule in section 1.
Fifteen others append `01` on both inputs. These counts apply only
to the finite search described here.

**Why all three conditional tables work.** The only difference is
F on 1, which can be `0LC`, `0LL` or `0LM`. The two entries into F are
D on 0 and Y on 1. Both write 1 and move right. F on 1 therefore moves
left onto a known 1, and C, L and M all execute `1LL` there.
The [variant proof](../UTMs/Binary14/Variants.lean) establishes that
the tape and head position coincide at every step from L, on arbitrary
finite inputs. All three tables are universal.

For additional tests run `python3 tools/check_binary14.py`. The script
compares both Markdown tables to the Lean source, runs the small example
and short cyclic programs, and independently tests the word, packet and
generation constructions. The Lean proof is independent of the search
and the Python checks.

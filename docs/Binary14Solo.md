# One packet per tape record

The `--solo` compiler runs any binary machine on any of the [twelve
fourteen-state tables](Binary14Routes.md). It preserves the bit under
the head at halt and diverges when the source diverges. [Lean proves
this for the complete file](../UTMs/Binary14/Solo/Universal.lean),
including byte alignment. The [polynomial bound](../UTMs/Binary14/Solo/Bound.lean)
counts individual head moves on the fourteen-state machine.

The [earlier polynomial compiler](Binary14Poly.md) uses four packets
per record and keeps its clock in a separate row of cells. Here
**each record takes one packet and the records carry the clock**.
The self-simulation of the 640-step example takes 13,539,169 packet
operations, down from 459,498,145.

Add [`--dense`](Binary14Dense.md) after the tape to pack the program
and data. This keeps the packet count and reduces the self-simulation
to 207.5 MiB plus one byte. The examples below use the original layout.

## Try it

In the first example, A halts on 0. On 1 it leaves the 1 intact and
moves left into A. With a single 1 it takes one step and halts on 0.

```sh
lake --wfail build tape14
lake exe tape14 --solo ---1LA 1 --export example.bin
python3 tools/run_compact14.py example.bin --moves
```

The [file runner](../tools/run_compact14.py) reconstructs the program
and processes the binary queue directly. It gets no source table.
The file occupies 80.75 MiB plus one byte.

```text
134217728 commands per period, 408944640 data cells
Halt after 101 full periods and the remaining deletions
Target D0 events  13617332225
Target final gap  8322023427
Final scanned bit  0
Target head moves  495400612768543949723
```

Use these commands to obtain the same measurements without the file.

```sh
lake exe tape14 --solo ---1LA 1 --run 1
lake exe tape14 --solo ---1LA 1 --packets 101 --moves
```

* [`--run LIMIT`](../UTMs/Binary14/Solo/Predict.lean) runs the
  source machine. The limit counts source steps.
* [`--packets LIMIT`](../UTMs/Binary14/Solo/Packets.lean) runs the
  reduced four-position queue. Its limit counts whole program periods.
  Add `--moves` for the exact number of head moves on the reference table.
  The D0 count, gap and answer apply to all twelve tables.
* Omit both flags to see the file size. `--export FILE [MAX_MiB]` writes
  a new file up to 1024 MiB by default. The first cell is the low bit
  of the first byte. The starting state is L on the leftmost 1.

A budget reached with work remaining gives no verdict on eventual
halting. For a numerical output or the full final tape, see the
[numerical compiler](Binary14Compact.md) and [recorder](Binary14Readback.md).

| Source | Input | Classes | Bytes | Packets | Final bit |
|:--|:--|--:|--:|--:|--:|
| `------` | `0` | 2 | 1,323,009 | 17 | 0 |
| `---1LA` | `1` | 491 | 84,672,513 | 101 | 0 |
| `1RA---` | `1@01` | 493 | 94,896,129 | 122 | 1 |
| `0LB1LB_1LC1LC_0RD1RD_------` | `011` | 1,452 | 759,169,025 | 372 | 1 |
| Self | `111010110110011` | 9,647 | 13,925,089,281 | 13,539,169 | 0 |

## Four passes

Each [packet](Binary14Compact.md#four-positions) has a fixed shift
of $-1,0$ or $+1$. The counter $q$ is a residue modulo four. An upward
wrap produces two packets and a downward wrap produces none. All other
transitions emit one. The choice of label can depend on the entering
position, the input label and the output index.

A [scan](../UTMs/Binary14/Solo/Controller.lean) has four header packets
and $n$ records. Each record can signal one bit. Its update sees the
number of signals strictly before it and the number in the whole row,
both modulo four. The header may insert one new record in front. Here
is how this fits into [four queue passes](../UTMs/Binary14/Solo/Pass.lean).

1. Start at position zero. Each signaling record increments the counter.
   Save the position before the increment. On a wrap, insert a temporary
   packet immediately before that record. Every other signaling record
   remembers that it must undo its increment.
2. Hold the counter at the final position $p$ so that every packet sees
   it. Each record now has both residues and computes its new value.
3. The header increments $3-p$ times. At each original position $q$,
   the counter now reads $3-q$. A signaling record that did not wrap
   decrements the counter. At a wrap the temporary packet instead
   decrements from zero and disappears, leaving the record intact.
   The final position is $3-p$.
4. To return to zero the [header](../UTMs/Binary14/Solo/Header.lean)
   either decrements $3-p$ times or increments $p+1$ times. The second
   choice wraps on the last header packet and emits the inserted record.
   The other records hold the counter fixed.

For $a$ signals the [exact cost](../UTMs/Binary14/Solo/Execute.lean) is

$$
4(n+4)+2\lfloor a/4\rfloor.
$$

Each temporary packet survives two passes. Every scan costs an even
number of operations, including the one that inserts a new record.

## Selecting a stack top

Filter the records by side to read the left or right stack, nearest
bit first. Spent records are ignored. If both stacks start empty, use
one spent record. After a successful source move one new record is
prepended and the selected record, if any, becomes spent.

For $n\ge1$ put $k=\lfloor\log_4(\max(1,n-1))\rfloor$ and $h=4^k$.
Then $h\le n\le4h$. Exactly $h$ records belong to the clock.
All records start active. A separate flag marks candidates on the
side the source head will move towards. While the clock has more than
one active record, repeat three scans.

1. Keep the first of every four candidate marks, including a partial
   last group. This keeps the nearest candidate.
2. Keep the first of every four active clock marks. The signal count
   before thinning is a power of four, so the residue zero means
   continue and one means this is the last round.
3. Keep the fourth of every four active marks outside the clock.

After $k$ rounds exactly one active clock mark remains. A last round
performs the first two scans. At most one candidate now remains.
Instead of thinning again, the third scan counts the surviving active
records outside the clock. There are exactly $\lfloor(n-h)/h\rfloor$
of them, between zero and three. The count equals three precisely
when $n=4h$. In that case promote all $n$ records into the clock.
Otherwise preserve the old membership. The clock and the other
records can share a single active flag since they are disjoint.

The [last scan](../UTMs/Binary14/Solo/Scans.lean) reads the selected
bit or zero for an empty stack. It spends the selected record, inserts
the written bit on the other side outside the clock, and resets the
marks for the new source state. The [invariant](../UTMs/Binary14/Solo/Invariant.lean)
and [step theorem](../UTMs/Binary14/Solo/Step.lean) check both stacks,
including all explicitly stored blanks.

## Measurements and time

There are $3k+4$ scans per source move. On a halt, the [countdown](../UTMs/Binary14/Solo/Finish.lean)
takes $4(n+4)+b-3$ more operations for the scanned bit $b$.
The total count $K$ is even exactly when $b=1$. At this point
three counter units remain. For period $P=256H$ the final gap and
total number of D0 events, including the failed deletion, are

$$
G=(156K+117)H+3,\qquad E=(256K+117)H+1.
$$

The [ordinary decoders](../UTMs/Binary14/Poly/Universal.lean) recover
the bit from either measurement without knowing $H$.

The [program](../UTMs/Binary14/Solo/Program.lean) merges equivalent
packet labels once for the entire source table. For $m$ explicit
cells on the two stacks, put $u=\max(1,m)$. The exact input length
before alignment is $(512+156(4+u))H+5$ cells. The [writer](../UTMs/Binary14/Solo/Effective.lean)
is primitive recursive for each fixed source. With $t$ moves before a
halt, each scan has at most $4+u+t$ packets at entry. Set

$$
D=\lfloor\log_4(\max(1,u+t-1))\rfloor,\qquad
W=5+u+5(t+1)(3D+4)(4+u+t).
$$

On each table the number of individual head moves is bounded by
$150(WP)^2$. This includes the stopping phase and any byte padding.

## Self-simulation and checks

Rename L to A and the remaining states to B through N to use the
reference table as its own source.

```sh
src=0LI1LA_0RC1RB_0RH1RB_---1LA_1RF1RE_0RD0LD_0RH1RG_1LE1RG_1LN1LA_0RB1RK_0RJ1RL_0RE1RM_1RL0RJ_0RJ1RF
lake exe tape14 --solo "$src" 111010110110011 --packets 13539169 --moves
```

```text
Halt after 13539169 packet operations and cleanup
Target D0 events  116300580065902593
Target final gap  70870667511201795
Final scanned bit  0
Target head moves  35294168708569075948838795129469699
```

[Lean checks](../UTMs/Binary14/Solo/Example.lean) the packet counts
101 and 13,539,169 in the kernel. The measurements in the proof keep
the reduction scale symbolic. The class counts and numerical head
move totals above come from execution.

Run `python3 tools/check_solo14.py` after building `tape14`.
The [test](../tools/check_solo14.py) reconstructs the packet table
and compares every bit of the first three files. It executes each
pass, checks both source stacks at every checkpoint, and exercises
clock changes up to 256 records. Add `--long` to check the four-state
file and all 13,539,169 packets of the self-simulation.

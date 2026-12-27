# Smaller programs for the twelve fourteen-state machines

`--reduce` shrinks the alphabet of the [four-position queue](Binary14Compact.md#four-positions)
before generating the binary program. All [twelve physical tables](Binary14Routes.md)
are unchanged. One reduced program works for **every starting tape and
state** of the chosen source. The program can depend on the source
instructions, even for sources with the same number of states.

The [four-pass compiler](Binary14Solo.md) uses this reduction by
default. Its clock fits in the tape records themselves.

The [`--dense` option](Binary14Dense.md) includes reduction and also
packs the lookup table into bit planes.

## Try it

Here is a numerical example that takes **57.4375 MiB plus one byte**.
The source `---1LA` halts on 0 and moves left on 1, leaving it intact.
Starting on a single 1 it takes one step and stops at the 0 immediately
to its left. Read the resulting `01` low bit first to get 2.

```sh
lake --wfail build tape14
lake exe tape14 --compact ---1LA 1 --reduce --export small.bin
python3 tools/run_compact14.py small.bin --moves
```

```text
67108864 commands per period, 347602944 data cells
Halt after 1580 full periods and the remaining deletions
Target D0 events  106062675969
Target final gap  64643923973
Answer  2
Target head moves  29650704971839334419805
```

For the [polynomial-time compiler](Binary14Poly.md), the same example
returns the final scanned bit, 0. The program shrinks from 8 GiB to
256 MiB. The whole tape occupies **880 MiB plus one byte**.

```sh
lake exe tape14 --poly ---1LA 1 --reduce --export decision.bin
python3 tools/run_compact14.py decision.bin --moves
```

```text
1073741824 commands per period, 5234491392 data cells
Halt after 287 full periods and the remaining deletions
Target D0 events  308654637057
Target final gap  188278112259
Final scanned bit  0
Target head moves  251489336295753533628875
```

The Python interpreter needs just the file. It decodes the cyclic
program, checks the input bits for each run of append instructions
and stops on an attempted deletion from an empty queue. An initial
gap of two ones selects the decision decoder. The numerical compiler
always starts with a longer gap.

### Running without files

```sh
lake exe tape14 --compact ---1LA 1 --reduce --run 1
lake exe tape14 --compact ---1LA 1 --reduce --packets 1580 --moves
lake exe tape14 --poly ---1LA 1 --reduce --packets 287 --moves
```

* `--run LIMIT` [executes the source](../UTMs/Binary14/Reduce/Run.lean).
  Its limit counts source steps.
* `--packets LIMIT` [executes the reduced queue](../UTMs/Binary14/Reduce/Execute.lean).
  Each successful packet operation accounts for a full program period.
  Cleanup is included in the eventual halt measurements. The optional
  `--moves` reports individual head moves on the first table in the
  [list of variants](Binary14Routes.md). The gap, D0 event count and
  answer apply to all twelve. An exhausted budget leaves the eventual
  outcome open.
* Omit both flags to see the sizes. `--export FILE [MAX_MiB]` writes a
  **new** file in tape order, low bit first, up to 1024 MiB by default.
  The program is built in memory. The file runner may need several
  times the file size in available memory.

## Examples

The columns count packet labels before reduction, labels visited by
the search and final classes. Each source row gives the actions on 0
and 1. `@` specifies the head position if it is away from the first bit.

| Compiler | Source | Tape | Original | Visited | Classes | Bytes |
|:--|:--|:--|--:|--:|--:|--:|
| Numerical | `------` | `1` | 467 | 114 | 53 | 15,056,897 |
| Numerical | `---1LA` | `1` | 467 | 260 | 216 | 60,227,585 |
| Numerical | `1RA---` | `1@01` | 467 | 260 | 125 | 49,283,074 |
| Decision | `------` | `1` | 35,042 | 344 | 8 | 1,802,241 |
| Decision | `---1LA` | `1` | 35,042 | 9,239 | 1,545 | 922,746,881 |
| Decision | `1RA---` | `1@01` | 35,042 | 9,240 | 1,569 | 1,904,214,017 |
| Decision | Self | `111010110110011` | 490,562 | 211,090 | 27,702 | 166,564,200,449 |

The last row simulates the [fourteen-state machine](../README.md#machine)
on a word that visits every instruction and halts after 640 steps.
Its program now occupies 4 GiB. To run it without expanding the whole
file, rename L to A and the remaining states to B through N.

```sh
src=0LI1LA_0RC1RB_0RH1RB_---1LA_1RF1RE_0RD0LD_0RH1RG_1LE1RG_1LN1LA_0RB1RK_0RJ1RL_0RE1RM_1RL0RJ_0RJ1RF
lake exe tape14 --poly "$src" 111010110110011 --reduce --packets 459498145 --moves
```

```text
Halt after 459498145 packet operations and cleanup
Target D0 events  7894118029242400769
Target final gap  4810478177136672771
Final scanned bit  0
Target head moves  162608983355873413064304956661477979851
```

## Why reduction works

The [search](../UTMs/Binary14/Reduce/Search.lean) starts at every label
that can occur initially. It follows all children of each visited
label for **each of the four positions**. Some visited labels may
therefore be unnecessary in actual runs. The search begins with all
visited labels in one class. It repeatedly splits classes according to
the shift and the ordered classes of the children. The shift fixes
the number of children for each incoming position. A representative
of each final class supplies its instructions.

A [separate checker](../UTMs/Binary14/Reduce/Plan.lean) tests a proposed
plan against the entire original alphabet. It verifies inclusion of
the initial labels, equality of the shifts, closure of the retained
set and equality of the ordered output lists after projection. If
validation fails or the class count exceeds the original size, the
compiler uses the original numbering. No claim of minimality is needed.

[Induction on packet operations](../UTMs/Binary14/Reduce/Simulation.lean)
now gives exactly the same queue length and position at every step.
Both queues stop together, even though several original labels may map
to one class. The binary interpreter uses the new program length.
For $P=256H$ commands per period, initial gap $g+2$ and $k$ complete
packet operations, the [measurement theorem](../UTMs/Binary14/Reduce/Program.lean)
gives

$$
E=(256k+117)H+1,\qquad G=g+(156k+117)H+3.
$$

Here $E$ counts D reading 0, including the final failed deletion, and
$G$ is the final run of ones measured two cells left of the head. The
decoder for each compiler was already independent of $H$.

* The [numerical file theorem](../UTMs/Binary14/Reduce/Export.lean)
  preserves the complete numerical answer and divergence. The program
  never grows. Check the **whole** file size before exporting large
  stacks. For a padded letter count $s$, the initial offset $g$ changes
  from $s$ to $27s\cdot156H$ when $H$ falls to or below $s$.
* The [decision file theorem](../UTMs/Binary14/Reduce/Universal.lean)
  preserves the final scanned bit and divergence. Its offset is zero.
  [The input length and polynomial time bound](../UTMs/Binary14/Reduce/Bound.lean)
  can only decrease or stay the same. Intermediate labels can merge.
  Use the original `--poly` format for [full tape readout](Binary14Readback.md).
* Both [file writers are primitive recursive](../UTMs/Binary14/Reduce/Effective.lean)
  for each fixed source. One reduced numerical program suffices to
  interpret every partial recursive program index and argument on
  all twelve tables.
* The [packet runner](../UTMs/Binary14/Reduce/Packets.lean) uses the
  smaller labels for every transition, including [cached instructions](../UTMs/Binary14/Reduce/Cache.lean).
  Its halt times use the [head movement formula](Binary14Motion.md).
  The [Lean examples](../UTMs/Binary14/Reduce/Example.lean) prove the
  packet counts and measurement formulas with the scale left symbolic.
  The class counts and numerical timings above come from execution.

## Independent checks

Run `python3 tools/check_reduce14.py`. The [test](../tools/check_reduce14.py)
reconstructs the classes and the physical program independently, checks
every bit in the first three numerical files and the smallest decision
file, and executes their recovered cyclic programs. It compares both
Lean runners, including incomplete runs and exact [head movement counts](Binary14Motion.md).
Add `--long` to check the full 880 MiB example and to execute all
459,498,145 reduced packets in the self-simulation.

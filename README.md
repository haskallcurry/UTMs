# Universal Turing machines in Lean

## A thirteen-state, two-symbol universal Turing machine

**Lean proves that this machine simulates every finite binary Turing machine with respect to halting.** It has 25 defined instructions and one halt. Start in L on the first bit of a finite input, with zero elsewhere on a single two-way tape. On compiled inputs the first bit is 1. The machine halts exactly when P reads 0.

[One fixed program](UTMs/Binary13/Complete.lean) suffices for an RE-complete halting set. Only the data varies, with a primitive recursive input translation. The [simulation](UTMs/Binary13/Universal.lean) preserves divergence and takes at least one physical transition per source step.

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

The saved state comes from changing what an append computes. A three-state scanner counts zeros modulo two and appends `101` or `0101`. The [proof guide](docs/Binary13.md) explains how the difference of one bit gives a programmable scan, space for new records, and a way to halt. The general construction uses very large constants.

**Try it.** The word `1000011110001` visits all 26 entries and halts after [exactly 68 moves](UTMs/Binary13/Example.lean). After building, run `lake env lean --run tools/Table13.lean 1000011110001 68`. Run `python3 tools/check_binary13.py` to reproduce the bounded search and check the queue sweeps independently.

## A four-state, five-symbol universal Turing machine

**This machine computes every partial recursive function with 19 defined instructions.** Start in A on the blank immediately left of a finite word over 1, 2, 3 and 4. All other cells of the two-way tape are blank (0). The sole halt is C reading 0. The [Lean proof](UTMs/FourFive/Complete.lean) gives one primitive recursive input translator and one primitive recursive decoder for all programs and arguments, including divergent computations.

| State | 0 | 1 | 2 | 3 | 4 |
|:---:|:---:|:---:|:---:|:---:|:---:|
| A | 0RC | 3LA | 4LA | 1LA | 2LA |
| B | 2LA | 3RB | 4RB | 1RB | 2RC |
| C | halt | 3RD | 4RD | 2RC | 1RB |
| D | 1LA | 3RD | 4RD | 3RA | 3LA |

```text
0RC3LA4LA1LA2LA_2LA3RB4RB1RB2RC_---3RD4RD2RC1RB_1LA3RD4RD3RA3LA
```

The construction changes three entries of [a9lim’s System Z candidate](https://github.com/a9lim/utmost/blob/04c93310501408ea6fff16cebfb2d1b1e67461bf/universality/grill/system-4x5.md). Exchanging the two append symbols recovers the binary queue rule used by our fourteen-state machine. Starting the register sweep with carry one sends a failed dequeue to the halt. [How the proof works](docs/FourFive.md) explains why that halt cannot occur early on a compiled input.

**Try it.** The nine-symbol word `434132222` visits all 20 entries and halts after [exactly 426 moves](UTMs/FourFive/Example.lean). After building, run `lake env lean --run tools/Table45.lean 434132222 426` or `python3 tools/check_fourfive.py`. The latter compares the Lean table with both copies in the documentation and checks the physical sweeps against a separate queue interpreter.

## A fourteen-state, two-symbol universal Turing machine

**A fixed machine with 14 working states and two symbols computes every partial recursive function.** It uses one two-way tape with a finite input and zero everywhere else. Start in state L on the leftmost 1. Each of the 27 defined instructions writes one bit and moves one cell. The machine halts exactly when C reads 0.

The [Lean proof](UTMs/Binary14/Result/Partrec.lean) gives a single primitive recursive input format for a program index and a natural number. **One run of ones on the halted tape carries the answer.** Count leftward starting two cells left of the head. A fixed primitive recursive function of that count recovers the result. If the program diverges, so does the machine.

```lean
theorem functional_universality :
    ∃ (write : ℕ → ℕ → List Bool) (read : ℕ → ℕ),
      Primrec₂ write ∧ Primrec read ∧ (∀ i n, (write i n).head? = some true) ∧
      ∀ f : ℕ →. ℕ, Partrec f ↔ ∃ i, ∀ n, compute read (write i n) = f n
```

The [output compiler](UTMs/Binary14/Result/Universal.lean) works for any finite binary machine and starting configuration. It preserves the binary number under and to the right of the final source head, least significant bit first. For example, Lean [proves](UTMs/Binary14/Result/Example.lean) that a program computing $2n+1$ gives 13 on input 6.

**Try a complete compiled tape.** The [packed compiler](docs/Binary14Dense.md) fits this example into 1,882,113 bytes. The simulated machine starts on a single 1, moves left and halts with the number 2 under and to the right of its head.

```sh
lake exe tape14 --compact ---1LA 1 --dense --export example.bin
python3 tools/run_compact14.py example.bin --moves
```

The [independent runner](tools/run_compact14.py) uses only the exported file. It batches operations of the binary queue. The example takes 1,580 periods and leaves a run of 2,020,122,629 ones. Use `lake exe tape14 --compact ---1LA 1 --dense --packets 1580 --moves` to reproduce the measurements without the file.

**The machine can [run itself from a file](docs/Binary14Dense.md#reproduce-the-self-simulation).** On `111010110110011` the reference table visits all 28 entries and halts in 640 steps. Simulating that same computation on the same table takes [13,539,169 queue periods](UTMs/Binary14/Dense/Example.lean). The file occupies 207.5 MiB plus one byte.

**All [24 tables](docs/Binary14Boundary.md) also support [polynomial-time simulation](docs/Binary14Solo.md).** For a fixed binary source the input size is linear in its tape length. The machine returns the final scanned bit and preserves divergence. The [Lean time bound](UTMs/Binary14/Boundary/Polynomial.lean) counts individual head moves, including cleanup. Try `lake exe tape14 --solo ---1LA 1 --dense --packets 101 --moves` to execute the queue without creating a file.

### Choosing an input format

For the one-step example `---1LA` on `1`, the bit under the final source head is 0 and the binary number beginning there is 2. Each row uses the same physical machine. Add `--run 1` to calculate the result or `--export FILE` to create the indicated file.

| Arguments to `tape14` | Result | Bytes | Packet operations |
|:--|:--|--:|--:|
| [`--compact ---1LA 1`](docs/Binary14Compact.md) | Number 2 | 120,455,169 | 1,580 |
| [`--compact ---1LA 1 --reduce`](docs/Binary14Reduce.md) | Number 2 | 60,227,585 | 1,580 |
| [`--compact ---1LA 1 --dense`](docs/Binary14Dense.md) | Number 2 | 1,882,113 | 1,580 |
| [`--poly ---1LA 1 --reduce`](docs/Binary14Reduce.md) | Bit 0 | 922,746,881 | 287 |
| [`--poly ---1LA 1 --dense`](docs/Binary14Dense.md) | Bit 0 | 14,417,921 | 287 |
| [`--solo ---1LA 1`](docs/Binary14Solo.md) | Bit 0 | 84,672,513 | 101 |
| [`--solo ---1LA 1 --dense`](docs/Binary14Dense.md) | Bit 0 | 2,646,017 | 101 |

The [single-packet format](docs/Binary14Solo.md) uses each record for both storage and timing. It includes [alphabet reduction](docs/Binary14Reduce.md). The [packed layout](docs/Binary14Dense.md#one-bit-plane-for-each-signal) stores one bit from each label in a shared row. For any given four-position rule table, Lean [proves](UTMs/Binary14/Dense/Size.lean) it uses at most one sixteenth of the program and payload cells. For a [live view of the entire simulated tape](docs/Binary14Readback.md), use `--poly` without either compression option.

**Only one repetition count needs to change.** Lean [defines three fixed binary strings](UTMs/Binary14/Fixed/Words.lean) $u,v,w$ and [proves](UTMs/Binary14/Fixed/Universal.lean) that all three variants compute every partial recursive function on inputs $uv^kw$. A primitive recursive map takes a program index and argument to $k$. Halting on these inputs is recursively enumerable complete as a predicate of $k$. [Six copies halt and seven run forever](docs/Binary14Fixed.md).

**The answer can also be read by counting transitions.** On the fixed words, count how often D reads 0 through the halt. That count alone [determines the answer](UTMs/Binary14/Fixed/Tally.lean). Try `lake exe tape14 --wrap 11 --run 18` to [calculate both measurements](docs/Binary14Run.md) from 18 simulated steps.

**Every simulated step is observable**, including on infinite runs. At specified counts of transitions out of D reading 0, the tape gives the source state, scanned bit and both sides of its tape. The [first output compiler](docs/Binary14Trace.md) uses a fixed schedule. The [polynomial-time compiler](docs/Binary14Readback.md) uses marks on the tape to schedule the next read. In both cases the reader needs only the ordered list of source states. Try `lake exe tape14 --poly 1RA1RA 0 --observe 17` to see the first 17 ones written during an infinite sweep.

### Machine

Read an entry as write, move, next state. For instance, `0RJ` writes 0, moves right and enters J. The [Lean definition](UTMs/Binary14/Machine.lean) includes proofs of the dimensions and the unique halt condition.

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

The [search](docs/Binary14.md#6-reproducing-the-search) also found two interchangeable choices for F reading 1. Replace `0LC` by `0LL` or `0LM`. Lean [proves](UTMs/Binary14/Variants.lean) that all three machines have identical tapes and head positions after every step from L and halt at the same time. They [compute the same functions](UTMs/Binary14/Result/Partrec.lean) with the same input and output conventions.

**Twenty-four tables share one compiler.** A second [search in Lean](UTMs/Binary14/Routes/Search.lean) varies three instructions and checks 6,272 combinations. Exactly [twelve tables](docs/Binary14Routes.md), including the three above, pass the local return tests. A separate [proof for arbitrary tapes](UTMs/Binary14/Routes/Universal.lean) establishes that they agree on halting, the decoded answer and the final D0 count. Two leave the run of ones immediately beside the halted head.

A [wider search](tools/find_boundary14.cpp) also changes how the head turns at the left end of the program. It finds [twelve more tables](docs/Binary14Boundary.md), ten of which halt on a 1. Lean [proves universality with the same input and decoder](UTMs/Binary14/Boundary/Universal.lean) for all 24. Each takes [at most twice the reference time](UTMs/Binary14/Boundary/Finish.lean) on compiled inputs.

**Try it.** Start on the first bit of `1010111010101011011010` in state L. The machine makes 429 transitions and stops in C on a zero. Lean [checks the exact count](UTMs/Binary14/Example.lean). This small program exercises both ways to append to the queue.

An even shorter input, `111010110110011`, visits **every entry of the table**. The three interchangeable variants execute 640 transitions before the halt. Across all 24 tables, Lean [checks a visit time for every state and bit](UTMs/Binary14/Boundary/Example.lean) and eight distinct halt times from 640 to 906 moves.

Download and open the [offline tape explorer](tools/explore_binary14.html) to step through either example. With **Route** set to `1LL`, select **Compare variants** and change the F instruction to see the three possible states, then step once to see them converge. Choose **End** and switch to **Tip 0RV** to see a machine halt directly on the measured run. You can also load your own finite input.

### How it works

The program cycles through integers $k$. Each integer consumes a bit from a queue. On a 0 it appends $1^k$, and on a 1 it appends $(01)^k$. The difference in output lengths shifts where the next bits land. The compiler uses these shifts to select entries of a lookup table. The numerical construction simulates the two children of each Genera Tag production. The polynomial-time constructions count marks modulo two or four to select and update the nearest bit of a stack.

* The [construction and proof guide](docs/Binary14.md) follows the tape sweeps, the cyclic program, the 18-position counter and the stopping mechanism.
* The [compact construction](docs/Binary14Compact.md) uses binary addresses, a four-position counter and five passes per generation. Lean [proves](UTMs/Binary14/Compact/Padding.lean) the result for every byte of the exported tape, including the final padding.
* The [polynomial-time compiler](docs/Binary14Poly.md) uses the same four-position counter. It [simulates the entire source configuration](UTMs/Binary14/Poly/Run.lean) in a row of records. The [four-pass scans](UTMs/Binary14/Solo/Execute.lean) cut the packet count of the 640-step self-simulation from [459,498,145](UTMs/Binary14/Poly/Example.lean) to [13,539,169](UTMs/Binary14/Solo/Example.lean).
* The [output proof guide](docs/Binary14Output.md) explains how the machine returns a number and connects it to Mathlib's partial recursive functions.
* The [fixed words](docs/Binary14Fixed.md) use a reflected copy of the machine as the source. The tape reader can inspect them with `lake exe tape14 --fixed 6 header:12`.
* The [one-block construction](docs/Binary14Output.md#one-variable-block-count) replaces the variable padding and initial gap with a preamble read by the source machine.
* [`Binary14.simulates` and `Binary14.universal`](UTMs/Binary14/Universal.lean) relate the source to the fixed transition table at source step boundaries. Each continuing step takes a finite positive number of target transitions. A source halt permits finite cleanup.
* The [fixed-program theorem](UTMs/Binary14/Completeness.lean) and [input theorem](UTMs/Binary14/Input.lean) prove RE-completeness both with a fixed program and under the leftmost input convention.

For one source state, the [compact compiler](UTMs/Binary14/Compact/Size.lean) reduces the program from the $2^{91}$ cells of the [halting compiler](UTMs/Binary14/Size.lean) and the [first output compiler](UTMs/Binary14/Result/Size.lean) to $2^{28}$ cells. Lean [checks the exact 118,602,810,486,822,039,202,253 head moves](UTMs/Binary14/Motion/Example.lean) for the [original compact example](docs/Binary14Motion.md). Data size still depends on the values of the two binary stacks. The 429-step example uses the queue interpreter directly.

You can [inspect any cell of the output compiler's tape](docs/Binary14Access.md) without expanding it. For example, `lake exe tape14 ---1RA 1 delimiter-8:12` prints `101010110111` across the program boundary. Lean [proves](UTMs/Binary14/Access/Input.lean) that the reader gives the same length and every bit of the full input.

## A two-state, thirteen-symbol universal Turing machine

Lean verifies that this **two-state, thirteen-symbol Turing machine** simulates every finite-state binary Turing machine with respect to halting. It uses a single tape, blank in both directions outside a finite input, and halts by executing a designated instruction.

The construction saves one symbol in [ais523’s Grill Tag interpreter](https://codegolf.stackexchange.com/a/265539). The key observation is that the head reaches fresh tape in different states at the two ends. On the left it reaches a blank in state 0 and grows a reflector. On the right it reaches a blank in state 1 and extends the queue. Both operations can use the same blank, `q`.

The [main theorem](UTMs/Grill13/Universal.lean) is `UTMs.Grill13.universal`.

```lean
theorem universal (M : Binary.Machine Q) (c : Binary.Config Q) :
    Halts machine.step (compile M c) ↔ Halts M.step c
```

The source supplies a finite enumeration of its states, decidable state equality and a partial transition table. The starting head position, state and tape are arbitrary. The compiler is a total Lean definition. Its program depends only on the source machine. The input determines the initial queue.

The [fixed-program theorem](UTMs/Grill13/Completeness.lean) strengthens the result. There exists a single program for which varying just the finite binary queue gives a recursively enumerable complete halting set. For every recursively enumerable predicate, Lean proves the existence of a primitive recursive input translation. The proof uses [Mathlib’s translations from partial recursive functions](UTMs/Computability/Partrec.lean) and establishes [primitive recursiveness of the queue encoder](UTMs/Computability/Queue.lean). The executable compiler above takes an explicit binary machine. The fixed-program theorem is existential.

### Machine

An entry gives the symbol to write, the direction to move and the next state. `H` halts after the write and move. Start in state 1 scanning the first `>` of `PP W > Q e`, where spaces are for readability, `W` is the encoded program and `Q` is the queue.

| Read | State 0 | State 1 |
|:---:|:---:|:---:|
| `p` | `PL0` | `qR0` |
| `P` | `pL0` | `pR1` |
| `q` | `PR1` | `oL0` |
| `>` | `<R0` | `<R1` |
| `<` | `>L0` | `<L0` |
| `i` | `aR0` | `<L1` |
| `I` | `AR0` | `<R0` |
| `a` | `xL0` | `iL1` |
| `A` | `XL0` | `IL1` |
| `x` | `AR0` | `AR1` |
| `X` | `aR0` | `aR1` |
| `e` | `oL0` | `eLH` |
| `o` | `eL1` | `AR1` |

For example, the Grill Tag program `[1, 0]` on queue `1` starts on `PPppPpPPpP>Ie`. Lean [checks the exact run length of 2,488 transitions](UTMs/Grill13/Example.lean).

### Proof guide

1. [Binary machine to Genera Tag](UTMs/Binary/Compiler.lean). Store the bits on each side of the head as an integer, nearest bit first. Three generations update the stacks, distribute the scanned bit and reset the phase. This uses the [two-stack construction of Cocke and Minsky](https://research.ibm.com/publications/universality-of-tag-systems-with-p-2) and [Genera Tag](https://esolangs.org/wiki/Genera_Tag).
2. [Genera Tag to Grill Tag](UTMs/Genera/Generation.lean). Each parent produces a pair of blocks. A halt child displaces the remaining blocks by `3a` program slots, so the queue drains. See the [Grill Tag block construction](https://esolangs.org/wiki/Grill_Tag#Computational_class).
3. [Grill Tag to the fixed machine](UTMs/Grill13/Interpreter.lean). The proof checks the [program encoder](UTMs/Grill13/Encoder.lean), [left boundary and program sweeps](UTMs/Grill13/Program.lean) and [queue operations](UTMs/Grill13/Queue.lean) against the [transition table](UTMs/Grill13/Machine.lean). It covers every nonempty cyclic program and finite queue.

[Each simulation](UTMs/Simulation.lean) takes a finite, positive number of target steps per continuing source step and permits finite cleanup on halt. The proofs use Mathlib’s `StateTransition.eval` without any time bound.

## Build

The project pins Lean and Mathlib to v4.37.0. With [Elan](https://github.com/leanprover/elan) installed, run the following in the repository root.

```sh
lake exe cache get
lake --wfail build
```

Inspect the table, theorem statements and axiom dependencies with `lake env lean tools/Check.lean`. Run `lake check --paranoid` to export the project and replay the proof with the bundled checkers on a system supporting Bubblewrap. The main theorems use only `propext`, `Classical.choice` and `Quot.sound`.

Run `python3 tools/check_boundary14.py` with a C++17 compiler to reproduce the wider search and compare the results with the [24 tables printed by Lean](tools/Tables14.lean).

Run `lake exe tape14 --check` to test the tape reader, fixed input format, compact byte writer and decision compiler. Run `python3 tools/check_dense14.py --long` to compare nine short files and the full self-simulation against an independent reconstruction. Run `python3 tools/check_solo14.py` to check the four-pass scans and three complete files. Run `python3 tools/check_reduce14.py` to rebuild the reduced programs and check their binary files. Run `python3 tools/check_poly14.py` to compare polynomial-time simulations with an independent packet interpreter. Run `python3 tools/check_compact14.py --more` to generate and verify three complete binary files. Run `python3 tools/check_runner.py` to compare bounded runs with a separate simulator and `python3 tools/check_motion14.py` to verify head movement counts. For additional finite tests, run `python3 tools/check_binary14.py` to simulate short programs on an otherwise blank tape and check the compiler layers. Run `python3 tools/check_output.py` to compare direct source runs with execution of their compiled packet programs.

## Credits

The four-state machine uses the toggle layout and inverted outputs suggested in [a9lim’s System Z notes, sections 4 and 6.5](https://github.com/a9lim/utmost/blob/04c93310501408ea6fff16cebfb2d1b1e67461bf/universality/grill/system-4x5.md). The carry-one turn, shortened register and reduction through the binary queue give the halting construction proved here.

Both binary machines use the program sweeps from the supplied notes *Four binary Grill Tag walkers* (`grill_walkers.md`). The thirteen-state machine changes the queue operation to a parity scan. The fourteen-state machine uses a different bit queue rule and compiler.

The two-state machine adapts [ais523’s 2023 answer](https://codegolf.stackexchange.com/a/265539) with a shared blank, a growing left boundary and an explicit right end marker. The adapted material from both sources is distributed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

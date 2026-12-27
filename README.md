# Universal Turing machines in Lean

## Preliminary announcement

Our first construction is a **two-state, thirteen-symbol Turing machine** intended to simulate every finite-state binary Turing machine. It uses a single tape, blank in both directions outside a finite input, and halts by executing a designated instruction.

The construction saves one symbol in [ais523’s Grill Tag interpreter](https://codegolf.stackexchange.com/a/265539). The key observation is that the head reaches fresh tape in different states at the two ends. On the left it reaches a blank in state 0 and grows a reflector. On the right it reaches a blank in state 1 and extends the queue. Both operations can use the same blank, `q`.

**Proof status.** Lean checks the [transition table, dimensions and unique halting instruction](UTMs/Grill13/Machine.lean). The [interpreter theorem](UTMs/Grill13/Interpreter.lean) proves halting equivalence with every nonempty Grill Tag program on every finite queue. The compilation of binary machines to Grill Tag is in progress. The target theorem says that a binary machine halts on a given finite input if and only if this fixed machine halts on the compiled input.

## Machine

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

For example, the Grill Tag program `[1, 0]` on queue `1` starts on `PPppPpPPpP>Ie`. Lean [checks the exact run length of 2,488 transitions](UTMs/Grill13/Example.lean). The construction concerns two working states and thirteen tape symbols. The reversed dimensions are a separate question.

## Proof plan

1. Encode the parts of a binary tape on either side of the head as two integers. Simulate a step in three [Genera Tag](https://esolangs.org/wiki/Genera_Tag) generations.
2. Use [Grill Tag](https://esolangs.org/wiki/Grill_Tag#Computational_class) blocks to encode the generations. A designated halt symbol changes the alignment so the queue drains.
3. Prove directly from the table that the machine executes a cyclic Grill Tag program. Each simulated step must take a finite, positive number of transitions to preserve both halting and divergence.

## Build

The project pins Lean and Mathlib to v4.37.0. With [Elan](https://github.com/leanprover/elan) installed, run the following in the repository root.

```sh
lake exe cache get
lake build
```

The transition table and interpreter adapt [ais523’s 2023 answer](https://codegolf.stackexchange.com/a/265539) with a shared blank, a growing left boundary and an explicit right end marker. The adapted material is distributed under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/).

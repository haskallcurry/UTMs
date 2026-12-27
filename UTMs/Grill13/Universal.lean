module

public import UTMs.Binary.Compiler
public import UTMs.Grill13.Interpreter

/-!
# Universality of the two-state, thirteen-symbol machine

The compiler is a total Lean definition. Its input consists of an arbitrary
finite binary transition table, head state and tape. The program on the
target tape depends on the table alone. Only the initial queue depends on
the source configuration.
-/

@[expose] public section

namespace UTMs.Grill13

variable {Q : Type} [DecidableEq Q]

/-- Compile a binary machine and its finite initial configuration to the
tape of the fixed two-state machine. -/
def compile (M : Binary.Machine Q) (c : Binary.Config Q) : Config :=
  init (Binary.program M) (Binary.queue M c)

/-- The machine starts in state 1 on the separator, with a finite program
and finite queue between the two markers. -/
theorem compile_layout (M : Binary.Machine Q) (c : Binary.Config Q) :
    compile M c = start (program (Binary.program M)) ((Binary.queue M c).map idleBit) := rfl

/-- Halting equivalence with every finite-state binary Turing machine.
There is no bound on the number of source or target transitions. -/
theorem universal (M : Binary.Machine Q) (c : Binary.Config Q) :
    Halts machine.step (compile M c) ↔ Halts M.step c :=
  (interpreter_correct _ _ (Binary.grammar M).program_ne_nil).trans
    (Binary.compile_correct M c)

end UTMs.Grill13

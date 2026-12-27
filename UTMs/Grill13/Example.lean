module

public import UTMs.Grill13.Interpreter

/-! # A concrete, kernel-checked run -/

@[expose] public section

namespace UTMs.Grill13

open Sym

/-- The example in the construction, with the head on the separator. -/
theorem example_input :
    init [1, 0] [true] = start [p, p, P, p, P, P, p, P] [I] := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
/-- Check both sides of the halting transition to exclude earlier halting. -/
theorem example_steps :
    (runFor step 2487 (init [1, 0] [true])).isSome ∧
    runFor step 2488 (init [1, 0] [true]) = none := by decide +kernel

end UTMs.Grill13

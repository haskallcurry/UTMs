module

public import UTMs.Binary14.Motion.Run
public import UTMs.Binary14.Compact.Example

/-!
# The exact number of head moves in the one-step example

The numeral is checked by reduction in the kernel. The general
correctness theorem transfers the result to the raw transition table.
-/

@[expose] public section

namespace UTMs.Binary14.Motion.Example

open State
open Compact.Example (source example_run)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem count : moves source Compact.Example.start 1 2 = 118602810486822039202253 := by decide +kernel

theorem steps {r : State} (h : r = C ∨ r = L ∨ r = M) :
    Stops r (Compact.inputWord source Compact.Example.start) 118602810486822039202253 ∧
    Stops r (Compact.fileWord source Compact.Example.start) 118602810486822039202253 := by
  have hs := run_correct h example_run
  dsimp only at hs
  rw [count] at hs
  exact hs

end UTMs.Binary14.Motion.Example

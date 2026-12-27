module

public import UTMs.Binary14.Solo.Effective
public import UTMs.Binary14.Solo.Packets
public import UTMs.Binary14.Poly.Example

/-!
# Packet counts on the short example and the self-simulation

Both numbers come from the source clock. Its correctness theorem
relates them to the queue and to every reduced binary implementation.
The scale need not be computed in the kernel.
-/

@[expose] public section

namespace UTMs.Binary14.Solo.Example

open Compact.Example (source)
open Poly.Example (selfInput)

theorem one : clock source Compact.Example.start 1 = some (1,101) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem self_run : clock Binary14.machine selfInput 640 = some (640,13539169) := by
  decide +kernel

theorem observed {Q : Type} [DecidableEq Q] {M : Binary.Machine Q}
    {c : Binary.Config Q} {fuel t k : ℕ} (h : clock M c fuel = some (t,k)) (r : Route) :
    let s := (rules M).scale
    Reduce.Observed r (fileWord M c) (Poly.finalGap s k) (Compact.totalD s k) ∧
      Poly.read (Poly.finalGap s k) = decide (k%2 = 0) := by
  have he := clock_correct M c fuel
  rw [h,Correct] at he
  exact ⟨measures M c r (padding M c) he.2.2,Poly.read_gap _ _⟩

theorem bit (r : Route) :
    let s := (rules source).scale
    Reduce.Observed r (fileWord source Compact.Example.start) (Poly.finalGap s 101)
      (Compact.totalD s 101) ∧ Poly.read (Poly.finalGap s 101) = false :=
  observed one r

theorem self (r : Route) :
    let s := (rules Binary14.machine).scale
    Reduce.Observed r (fileWord Binary14.machine selfInput) (Poly.finalGap s 13539169)
      (Compact.totalD s 13539169) ∧ Poly.read (Poly.finalGap s 13539169) = false :=
  observed self_run r

end UTMs.Binary14.Solo.Example

module

public import UTMs.Grill13.Universal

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

/-- State A on zero writes one and moves right to B. Every other
instruction is undefined. -/
def oneStep : Binary.Machine Bool where
  states := [false, true]
  covers q := by cases q <;> simp
  table q b := if q || b then none else some ⟨true, .right, true⟩

/-- Prove termination without executing the multi-million-cell target. -/
theorem oneStep_halts : Halts step (compile oneStep (Binary.input false [false])) := by
  apply (universal _ _).mpr
  exact halts_iff.mpr ⟨⟨true, [true], false, []⟩, .single rfl, rfl⟩

/-- A source machine which moves right forever. -/
def walk : Binary.Machine Unit where
  states := [()]
  covers q := by simp
  table _ b := some ⟨b, .right, ()⟩

theorem walk_diverges (w : List Bool) :
    ¬Halts step (compile walk (Binary.input () w)) := by
  rw [universal, halts_iff]
  rintro ⟨c, _, hc⟩
  cases hc

end UTMs.Grill13

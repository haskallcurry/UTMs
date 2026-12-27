module

public import UTMs.Binary14.Readback.Last
public import UTMs.Binary14.Result.Example
public import UTMs.Binary14.Poly.Example

/-!
# Recording a numerical answer and an infinite sweep
-/

@[expose] public section

namespace UTMs.Binary14.Poly.Example

open StateTransition
open Result.Example (prepend)
open Compact.Example (source)

theorem twice_plus_one (p : Route) (bs : List Bool) :
    (output prepend p (inputWord prepend (Binary.input 0 bs))).map Result.answer =
      Part.some (2*Binary.number bs+1) := by
  rw [recorded_answer]
  exact Part.eq_some_iff.mpr (Result.Example.prepend_result bs)

theorem thirteen (p : Route) :
    (output prepend p (inputWord prepend (Binary.input 0 [false,true,true]))).map Result.answer =
      Part.some 13 := twice_plus_one p _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem one_record : record source Compact.Example.start 1 = some ⟨0,[],false,[true]⟩ := by
  decide +kernel

/-- Move right, always writing a one. -/
def sweep : Binary.Machine (Fin 1) where
  states := [0]
  covers := by intro q; simp [show q = 0 from Subsingleton.elim _ _]
  table _ _ := some ⟨true,.right,0⟩

def rowAt (j : ℕ) : Binary.Config (Fin 1) := ⟨0,List.replicate j true,false,[]⟩

theorem sweep_run (j : ℕ) : runFor sweep.step j (rowAt 0) = some (rowAt j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [runFor_add,ih,Option.bind_some,rowAt,rowAt,List.replicate_succ]
    rfl

theorem sweep_forever (p : Route) : ¬ Halts p.tm.step (start sweep (rowAt 0)) := by
  rw [halts]
  intro hh
  obtain ⟨z,hz,he⟩ := UTMs.halts_iff.mp hh
  obtain ⟨n,hn⟩ := runFor_of_reaches hz
  rw [sweep_run] at hn
  cases hn
  cases he

theorem sweep_trace (p : Route) (j : ℕ) :
    (observe sweep p (inputWord sweep (rowAt 0)) j).map (fun z => z.2.1) = Part.some (rowAt j) := by
  rw [full_trace,sweep_run]; rfl

end UTMs.Binary14.Poly.Example

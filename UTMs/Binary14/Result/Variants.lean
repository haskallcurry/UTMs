module

public import UTMs.Binary14.Result.Universal
public import UTMs.Binary14.Variants

/-!
# Numerical output works with all three return choices
-/

@[expose] public section

namespace UTMs.Binary14.Variant

open State StateTransition

theorem Aligned.tape_eq {r : State} {x y : Config} (h : Aligned r x y) : x.tape = y.tape := by
  cases h <;> rfl

variable {r : State} (hr : r = C ∨ r = L ∨ r = M)
include hr

theorem respects : Respects step (variant r).step (Aligned r) := by
  intro c d h
  have hs := sync hr h
  cases hc : step c with
  | none =>
    rw [hc] at hs
    change (variant r).step d = none
    generalize (variant r).step d = e at hs ⊢
    cases hs; rfl
  | some e => exact (simulates hr).step h hc

theorem same_result (t : Tape Bool) (out : Tape Bool → ℕ) :
    (eval (variant r).step ⟨L, t⟩).map (fun c => out c.tape) =
      (eval step ⟨L, t⟩).map (fun c => out c.tape) := by
  have init : Aligned r ⟨L, t⟩ ⟨L, t⟩ := .same _ _ (by intro h; cases h)
  apply Part.ext
  intro n
  rw [Part.mem_map_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨d, hd, he⟩ := tr_eval_rev (respects hr) init hc
    exact ⟨d, he, congrArg out hd.tape_eq⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨d, hd, he⟩ := tr_eval (respects hr) init hc
    exact ⟨d, he, congrArg out hd.tape_eq.symm⟩

theorem result_universal {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q) :
    (eval (variant r).step (Binary.input L (Result.inputWord M c))).map
      (fun t => Result.decode t.tape) =
      (eval M.step c).map Result.answer :=
  (same_result hr _ Result.decode).trans (Result.universal M c)

end UTMs.Binary14.Variant

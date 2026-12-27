module

public import UTMs.Binary14.Motion.Execute

/-!
# Exact halt times for all three variants

The file may contain up to seven extra blank cells at the end.
The time is unchanged for the full file and for each choice of F1.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open State
open Compact.Padding (extra More one)

variable {r : State} {w v : Bits} {n : ℕ}

theorem variant_stops (h : r = C ∨ r = L ∨ r = M)
    (hs : ∃ z, Moves n (Binary.input L w) z ∧ step z = none) : Stops r w n := by
  obtain ⟨z,hz,hh⟩ := hs
  have he := Variant.lockstep h (Tape.atRight false [] w) n
  change Option.Rel _ (runFor step n (Binary.input L w))
    (runFor (variant r).step n (Binary.input L w)) at he
  rw [hz] at he
  generalize hu : runFor (variant r).step n (Binary.input L w) = a at he
  cases he with
  | some ha =>
    refine ⟨_,hu,?_⟩
    have hg := Variant.sync h ha
    rw [hh] at hg
    generalize (variant r).step _ = b at hg ⊢
    cases hg; rfl

theorem extra_moves (T : Binary.Machine State) (x : Config) (n i : ℕ) :
    ∃ k, runFor T.step n (extra x i) = (runFor T.step n x).map (fun d => extra d k) := by
  induction n generalizing x i with
  | zero => exact ⟨i,rfl⟩
  | succ n ih =>
    obtain ⟨j,hj⟩ := one T x i
    rw [runFor,runFor,hj]
    cases T.step x with
    | none => exact ⟨0,rfl⟩
    | some y => exact ih y j

theorem Stops.padding (h : Stops r w n) (he : More (Binary.input L w) (Binary.input L v)) :
    Stops r v n := by
  obtain ⟨z,hz,hh⟩ := h
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := extra_moves (variant r) (Binary.input L w) n i
  obtain ⟨_,he⟩ := one (variant r) z j
  rw [hz] at hj
  rw [hh] at he
  rw [Stops,hi]
  exact ⟨_,hj,he⟩

variable {Q : Type} [DecidableEq Q] {T : Binary.Machine Q} {c d : Binary.Config Q}
  {t g e y fuel : ℕ} (h : r = C ∨ r = L ∨ r = M)
include h

theorem time_correct (hr : runFor T.step t c = some d) (hd : T.step d = none) :
    let n := moves T c t (Result.answer d)
    Stops r (Compact.inputWord T c) n ∧ Stops r (Compact.fileWord T c) n := by
  have hs := variant_stops h (moves_correct hr hd)
  exact ⟨hs,hs.padding (Compact.file_padding T c)⟩

/-- A halting report gives the precise number of moves executed by
the target, on both the ideal word and the actual byte-aligned image. -/
theorem run_correct (hr : Compact.run T c fuel = .halts t g e y) :
    let n := moves T c t y
    Stops r (Compact.inputWord T c) n ∧ Stops r (Compact.fileWord T c) n := by
  have hs := Compact.run_correct T c h fuel
  rw [hr,Compact.Correct] at hs
  obtain ⟨_,⟨d,h₁,h₂,rfl⟩,_⟩ := hs
  exact time_correct h h₁ h₂

end UTMs.Binary14.Motion

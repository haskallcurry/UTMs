module

public import UTMs.Binary14.Repetition

/-!
# Three choices for the return from F

Both entries into F move right after writing one. Thus F on one can
move left to C, L or M. All three execute 1LL on the one just written.
The tables agree on every tape throughout every run starting in L.
-/

@[expose] public section

namespace UTMs.Binary14

open State StateTransition

/-- Only the destination of F on one is variable. -/
def variant (r : State) : Binary.Machine State :=
  { machine with table := fun q b =>
      if q = F ∧ b = true then left false r else table q b }

theorem variant_C : variant C = machine := by
  have he : (variant C).table = table := by
    funext q b
    cases q <;> cases b <;> rfl
  change Binary.Machine.mk machine.states machine.covers (variant C).table = _
  rw [he]; rfl

namespace Variant

inductive Aligned (r : State) : Config → Config → Prop
  | same (q : State) (t : Tape Bool) (h : q = F → t.left.headD false = true) :
      Aligned r ⟨q, t⟩ ⟨q, t⟩
  | returning (t : Tape Bool) (h : t.read = true) : Aligned r ⟨C, t⟩ ⟨r, t⟩

variable {r : State} (hr : r = C ∨ r = L ∨ r = M)
include hr

theorem sync {c d : Config} (h : Aligned r c d) :
    Option.Rel (Aligned r) (step c) ((variant r).step d) := by
  cases h with
  | same q t hf =>
    rcases t with ⟨l, b, u⟩
    cases q <;> cases b
    all_goals first
      | exact .none
      | exact .some (.same _ _ (by first | exact fun _ => rfl | exact fun h => nomatch h))
      | exact .some (.returning _ (hf rfl))
  | returning t h =>
    rcases t with ⟨l, b, u⟩
    change b = true at h
    subst b
    rcases hr with rfl | rfl | rfl
    all_goals exact .some (.same _ _ (by intro h; cases h))

theorem simulates : Simulates step (variant r).step (Aligned r) where
  step := by
    intro c d c' h hc
    have hs := sync hr h
    rw [hc] at hs
    generalize hg : (variant r).step d = e at hs
    cases hs with
    | some he => exact ⟨_, he, .single hg⟩
  stop := by
    intro c d h hc
    have hs := sync hr h
    rw [hc] at hs
    apply halts_now
    generalize (variant r).step d = e at hs ⊢
    cases hs; rfl

theorem lockstep (t : Tape Bool) (n : ℕ) :
    Option.Rel (Aligned r) (runFor step n ⟨L, t⟩) (runFor (variant r).step n ⟨L, t⟩) := by
  suffices ∀ c d, Aligned r c d →
      Option.Rel (Aligned r) (runFor step n c) (runFor (variant r).step n d) from
    this _ _ (.same L t (by intro h; cases h))
  induction n with
  | zero => exact fun _ _ h => .some h
  | succ n ih =>
    intro c d h
    rw [runFor, runFor]
    have hs := sync hr h
    generalize step c = a at hs ⊢
    generalize (variant r).step d = b at hs ⊢
    cases hs with
    | none => exact .none
    | some he => exact ih _ _ he

/-- Identical tape and head position after any number of steps, including early halt. -/
theorem same_tape (t : Tape Bool) (n : ℕ) :
    (runFor step n ⟨L, t⟩).map Cfg.tape =
      (runFor (variant r).step n ⟨L, t⟩).map Cfg.tape := by
  have hh := lockstep hr t n
  generalize runFor step n _ = a at hh ⊢
  generalize runFor (variant r).step n _ = b at hh ⊢
  cases hh with
  | none => rfl
  | some he => cases he <;> rfl

theorem equivalent (t : Tape Bool) :
    Halts (variant r).step ⟨L, t⟩ ↔ Halts machine.step ⟨L, t⟩ :=
  (simulates hr).halts_iff (.same _ _ (by intro h; cases h))

theorem universal {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q) :
    Halts (variant r).step (Binary.input L (inputWord M c)) ↔ Halts M.step c :=
  (equivalent hr _).trans (universal_input M c)

theorem input_complete :
    REComplete (fun w => Halts (variant r).step (Binary.input L w)) := by
  have he : (fun w => Halts (variant r).step (Binary.input L w)) =
      (fun w => Halts machine.step (Binary.input L w)) :=
    funext fun _ => propext (equivalent hr _)
  rw [he]
  exact Binary14.input_complete

end Variant

end UTMs.Binary14

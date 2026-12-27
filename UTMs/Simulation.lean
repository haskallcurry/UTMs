module

public import Mathlib.Computability.StateTransition

/-!
# Simulations with finite cleanup

A continuing source step must take a *positive* number of target steps. A source
halt may still require a finite number of target steps. We absorb these into the
last simulation step to use Mathlib's `StateTransition.tr_eval_dom`.
-/

@[expose] public section

namespace UTMs

open StateTransition Relation

variable {α β : Type*} {f : α → Option α} {g : β → Option β}

/-- Halting means termination of the unbounded deterministic computation. -/
def Halts (f : α → Option α) (a : α) : Prop := (eval f a).Dom

theorem halts_iff {a : α} : Halts f a ↔ ∃ z, Reaches f a z ∧ f z = none := by
  simp only [Halts, ← mem_eval, Part.dom_iff_mem]

theorem halts_now {a : α} (ha : f a = none) : Halts f a :=
  halts_iff.mpr ⟨_, .refl, ha⟩

theorem halts_of_reaches {a b : α} (h : Reaches f a b) (hb : Halts f b) : Halts f a := by
  unfold Halts
  rwa [reaches_eval h]

/-- Execute at most `n` transitions, stopping early on `none`. -/
def runFor (f : α → Option α) : ℕ → α → Option α
  | 0, c => some c
  | n+1, c => (f c).bind (runFor f n)

theorem runFor_add (m n : ℕ) (c : α) :
    runFor f (m+n) c = (runFor f m c).bind (runFor f n) := by
  induction m generalizing c with
  | zero => simp [runFor]
  | succ m ih => simp [Nat.succ_add, runFor, Option.bind_assoc, ih]

theorem reaches_of_runFor {n : ℕ} {a b : α} (h : runFor f n a = some b) :
    Reaches f a b := by
  induction n generalizing a with
  | zero => cases h; exact .refl
  | succ n ih =>
    cases he : f a with
    | none => simp [runFor, he] at h
    | some c =>
      simp only [runFor, he, Option.bind_some] at h
      exact .head he (ih h)

/-- A forward simulation with strict progress and a possibly delayed halt. -/
structure Simulates (f : α → Option α) (g : β → Option β) (R : α → β → Prop) : Prop where
  step : ∀ {a b a'}, R a b → f a = some a' → ∃ b', R a' b' ∧ Reaches₁ g b b'
  stop : ∀ {a b}, R a b → f a = none → Halts g b

theorem Simulates.halts_iff {R : α → β → Prop} (h : Simulates f g R)
    {a b} (hr : R a b) : Halts g b ↔ Halts f a := by
  let S := fun x y => (R x y ∧ f x ≠ none) ∨ (f x = none ∧ g y = none)
  have hs : Respects f g S := by
    rintro x y (⟨hxy, hx⟩ | ⟨hx, hy⟩)
    · obtain ⟨x', hx'⟩ := Option.ne_none_iff_exists'.mp hx
      rw [hx']
      obtain ⟨y', hr', hyy'⟩ := h.step hxy hx'
      by_cases end' : f x' = none
      · obtain ⟨z, hyz, hz⟩ := UTMs.halts_iff.mp (h.stop hr' end')
        exact ⟨z, .inr ⟨end', hz⟩, hyy'.trans_left hyz⟩
      exact ⟨y', .inl ⟨hr', end'⟩, hyy'⟩
    · rw [hx]
      exact hy
  by_cases ha : f a = none
  · exact iff_of_true (h.stop hr ha) (halts_now ha)
  exact tr_eval_dom hs (a₁ := a) (a₂ := b) (.inl ⟨hr, ha⟩)

/-- A nonempty run of the source gives a nonempty run of the target. -/
theorem Simulates.run {R : α → β → Prop} (h : Simulates f g R)
    {a a' : α} {b : β} (hr : R a b) (hs : Reaches₁ f a a') :
    ∃ b', R a' b' ∧ Reaches₁ g b b' := by
  induction hs with
  | single hstep => exact h.step hr hstep
  | tail _ hstep ih =>
    obtain ⟨u, hu, hs⟩ := ih
    obtain ⟨v, hv, ht⟩ := h.step hu hstep
    exact ⟨v, hv, hs.trans ht⟩

/-- Compose two simulations, preserving strict progress and finite cleanup. -/
theorem Simulates.trans {γ : Type*} {k : γ → Option γ}
    {R : α → β → Prop} {S : β → γ → Prop} (h : Simulates f g R) (i : Simulates g k S) :
    Simulates f k (Relation.Comp R S) where
  step := by
    rintro a c a' ⟨b, hab, hbc⟩ ha
    obtain ⟨b', hr, hs⟩ := h.step hab ha
    obtain ⟨c', ht, hu⟩ := i.run hbc hs
    exact ⟨c', ⟨b', hr, ht⟩, hu⟩
  stop := by
    rintro a c ⟨_, hab, hbc⟩ ha
    exact (i.halts_iff hbc).mpr (h.stop hab ha)

end UTMs

module

public import UTMs.Binary.Broadcast
public import UTMs.Genera.Generation

/-!
# Compiling arbitrary finite binary machines to Grill Tag

The generated program depends only on the source machine. A configuration
with an undefined instruction starts on an empty queue. When execution
*reaches* such a configuration the pending stop block instead has to drain.
-/

@[expose] public section

namespace UTMs.Binary

open List Genera Letter StateTransition

variable {Q : Type} [DecidableEq Q] (M : Machine Q)

/-- Extra dummy cells may occur anywhere in the represented word. -/
def Represents (p : Bool) (xs : List (Letter Q)) (g : Grill.Config) : Prop :=
  ∃ ys, clean ys = xs ∧ g = (grammar M).start p ys

omit [DecidableEq Q] in
private theorem no_stop_of_clean {ys xs : List (Letter Q)} (he : clean ys = xs)
    (hx : stop ∉ xs) : stop ∉ ys := by
  intro h
  exact hx (he ▸ mem_filter.mpr ⟨h, rfl⟩)

theorem Produces.simulate {M : Machine Q} {p q : Bool} {xs zs : List (Letter Q)}
    {g : Grill.Config} (h : Produces M p xs zs q) (hr : Represents M p xs g)
    (hn : xs ≠ []) (hx : stop ∉ xs) (hz : stop ∉ zs) :
    ∃ g', Represents M q zs g' ∧ Reaches₁ Grill.step g g' := by
  obtain ⟨ys, he, rfl⟩ := hr
  have he' : clean (next (grammar M) p ys) = zs := by rw [next_clean, he, h.out]
  have hq : advance (grammar M) p ys = q := by rw [advance_clean, he, h.phase]
  have hne : ys ≠ [] := by intro h; subst ys; exact hn he.symm
  have hs := (grammar M).generation p ys hne (no_stop_of_clean he hx) (no_stop_of_clean he' hz)
  rw [hq] at hs
  exact ⟨_, ⟨_, he', rfl⟩, hs⟩

theorem Produces.halt {M : Machine Q} {p q : Bool} {xs : List (Letter Q)}
    {g : Grill.Config} (h : Produces M p xs [stop] q) (hr : Represents M p xs g)
    (hx : stop ∉ xs) : Halts Grill.step g := by
  obtain ⟨ys, he, rfl⟩ := hr
  apply (grammar M).generation_stop _ _ (no_stop_of_clean he hx)
  change count stop _ = 1
  rw [← count_filter (p := real) (by rfl)]
  change count stop (clean _) = 1
  rw [next_clean, he, h.out, count_cons_self, count_nil]

/-- At step boundaries the phase is zero. At an undefined instruction we
only require the Grill Tag machine to terminate in finite time. -/
def Matches (c : Config Q) (g : Grill.Config) : Prop :=
  if M.fetch c = none then Halts Grill.step g else Represents M false (initial c) g

theorem compiler_simulates : Simulates M.step Grill.step (Matches M) where
  step := by
    intro c g c' hr hstep
    have hc : M.fetch c ≠ none := by
      intro h
      rw [Machine.step, h] at hstep
      cases hstep
    rw [Matches, ite_eq_right hc] at hr
    obtain ⟨g₁, hr₁, h₁⟩ := (first_generation M hstep).simulate hr
      (initial_ne_nil c) (initial_no_stop c) (middle_no_stop c')
    by_cases h : M.fetch c' = none
    · refine ⟨g₁, ?_, h₁⟩
      rw [Matches, ite_eq_left h]
      exact (second_stop M c' h).halt hr₁ (middle_no_stop c')
    · obtain ⟨g₂, hr₂, h₂⟩ := (second_generation M c' h).simulate hr₁
        (middle_ne_nil c') (middle_no_stop c') (finalWord_no_stop c')
      obtain ⟨g₃, hr₃, h₃⟩ := (third_generation M c').simulate hr₂
        (finalWord_ne_nil c') (finalWord_no_stop c') (initial_no_stop c')
      exact ⟨g₃, by rwa [Matches, ite_eq_right h], h₁.trans (h₂.trans h₃)⟩
  stop := by
    intro c g hr h
    have hc : M.fetch c = none := Option.map_eq_none_iff.mp h
    rwa [Matches, ite_eq_left hc] at hr

def program := (grammar M).program

def queue (c : Config Q) : List Bool :=
  if M.fetch c = none then [] else (grammar M).forward (initial c)

def compile (c : Config Q) : Grill.Config := ⟨program M, queue M c⟩

theorem compile_correct (c : Config Q) :
    Halts Grill.step (compile M c) ↔ Halts M.step c := by
  apply (compiler_simulates M).halts_iff
  unfold Matches compile queue
  split
  · exact Grill.halt_zeros _ 0
  · refine ⟨initial c, initial_clean c, ?_⟩
    simp [Grammar.start, Grammar.config, Grammar.base, program]

end UTMs.Binary

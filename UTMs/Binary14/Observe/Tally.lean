module

public import UTMs.Binary14.Observe.Total

/-!
# An external counter for D0 transitions

Increment a natural number on each defined transition from D reading 0.
The counter never influences execution. A readout can now be specified
as a partial function of the input, without inspecting the final tape.
-/

@[expose] public section

namespace UTMs.Binary14.Watch

open State StateTransition

def Event (x : Config) : Prop := x.state = D ∧ x.tape.read = false

instance (x : Config) : Decidable (Event x) := inferInstanceAs (Decidable (_ ∧ _))

def logged (f : Config → Option Config) (p : Config × ℕ) : Option (Config × ℕ) :=
  (f p.1).map (fun c => (c, if Event p.1 then p.2+1 else p.2))

def tally (f : Config → Option Config) (c : Config) : Part ℕ :=
  (eval (logged f) (c,0)).map Prod.snd

variable {f : Config → Option Config} {x y z : Config} {n : ℕ}

theorem tally_dom (f : Config → Option Config) (x : Config) : (tally f x).Dom ↔ Halts f x := by
  have h : Simulates f (logged f) (fun c p => p.1 = c) := by
    constructor
    · rintro a ⟨b,i⟩ d rfl ha
      exact ⟨(d, if Event b then i+1 else i), rfl,
        .single (by simp only [logged, ha, Option.map_some]; rfl)⟩
    · rintro a ⟨b,i⟩ rfl ha
      exact halts_now (by simp only [logged, ha, Option.map_none])
  exact h.halts_iff (b := (x,0)) rfl

theorem at_event (h : f x = some y) (hx : Event x) (m : ℕ) :
    monitor f (m+1) x = monitor f m y := by
  have hp : pause f x = none := ite_eq_left hx
  have he : x ∈ eval (pause f) x := mem_eval.mpr ⟨.refl, hp⟩
  rw [monitor, nextFor, Part.eq_some_iff.mpr he, Part.bind_some, h]
  exact Part.bind_some y _

theorem between (h : f x = some y) (hx : ¬Event x) (m : ℕ) :
    monitor f m x = monitor f m y ∨ m = 0 := by
  cases m with
  | zero => exact .inr rfl
  | succ m =>
    have hp : pause f x = some y := by unfold Event at hx; rw [pause, ite_eq_right hx]; exact h
    have he : Reaches (pause f) x y := .single hp
    left
    rw [monitor, monitor, nextFor, nextFor, reaches_eval he]

theorem total_stop (h : Total f n x) (hx : f x = none) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    have hp : pause f x = none := by unfold pause; split <;> simp [hx]
    have he : x ∈ eval (pause f) x := mem_eval.mpr ⟨.refl, hp⟩
    have hm := h.1
    rw [monitor, nextFor, Part.eq_some_iff.mpr he, Part.bind_some, hx] at hm
    change ((Part.none : Part Config).bind _).Dom at hm
    rw [Part.bind_none] at hm
    exact hm.elim

theorem total_advance (h : Total f n x) (hs : f x = some y) (i : ℕ) :
    ∃ j k, logged f (x,i) = some (y,j) ∧ j+k = i+n ∧ Total f k y := by
  obtain ⟨ha,hb⟩ := h
  by_cases hx : Event x
  · rw [at_event hs hx] at hb
    cases n with
    | zero =>
      have hm : y ∈ monitor f 0 y := Part.mem_some _
      rw [hb] at hm
      exact hm.choose.elim
    | succ n =>
      rw [at_event hs hx] at ha
      exact ⟨i+1,n, by simp only [logged, hs, Option.map_some, ite_eq_left hx],
        by omega, ha, hb⟩
  · rw [(between hs hx _).resolve_right (Nat.succ_ne_zero n)] at hb
    refine ⟨i,n, by simp only [logged, hs, Option.map_some, ite_eq_right hx], rfl, ?_, hb⟩
    rcases between hs hx n with he|rfl
    · rwa [← he]
    · trivial

theorem total_run {m : ℕ} (h : Total f n x) (hr : runFor f m x = some z)
    (hz : f z = none) (i : ℕ) : (z,i+n) ∈ eval (logged f) (x,i) := by
  induction m generalizing x n i with
  | zero =>
    cases hr
    rw [total_stop h hz]
    exact mem_eval.mpr ⟨.refl, by simp only [logged, hz, Option.map_none]⟩
  | succ m ih =>
    rw [runFor] at hr
    obtain ⟨y,hxy,hy⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨j,k,hs,he,hk⟩ := total_advance h hxy i
    rw [← he, reaches_eval (show Reaches (logged f) (x,i) (y,j) from .single hs)]
    exact ih hk hy j

theorem Total.tally_eq (h : Total f n x) (hh : Halts f x) : tally f x = Part.some n := by
  obtain ⟨z,hr,hz⟩ := UTMs.halts_iff.mp hh
  obtain ⟨m,hm⟩ := runFor_of_reaches hr
  have he := total_run h hm hz 0
  rw [Nat.zero_add] at he
  rw [tally, Part.eq_some_iff.mpr he]; rfl

end UTMs.Binary14.Watch

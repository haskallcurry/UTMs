module

public import UTMs.Binary14.Observe.Tally

/-!
# An external recorder for a stream of D0 events

The recorder has a saved value and a countdown. Each D0 decrements
the countdown. At zero, a reader looking at the right half of the
tape supplies a new value and a fresh countdown. This never changes
the physical machine, its tape or its number of transitions.
-/

@[expose] public section

namespace UTMs.Binary14.Watch

open StateTransition

theorem monitor_add (f : Config → Option Config) (m n : ℕ) (s : Config) :
    monitor f (m+n) s = (monitor f m s).bind (monitor f n) := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add]; exact (Part.bind_some s (monitor f n)).symm
  | succ m ih =>
    rw [Nat.succ_add,monitor,monitor,Part.bind_assoc]
    exact congrArg (Part.bind (nextFor f s)) (funext ih)

namespace Recorder

abbrev Memory (α : Type) := Option (α × ℕ)

variable {α : Type} (read : List Bool → Memory α) (f : Config → Option Config)

def count (y : Config) : Memory α → Memory α
  | none => none
  | some (a,n) => if n ≤ 1 then read y.tape.right else some (a,n-1)

def step (s : Config × Memory α) : Option (Config × Memory α) :=
  (f s.1).map (fun y => (y,if Event s.1 then count read y s.2 else s.2))

variable {x y z : Config} {n : ℕ}

theorem follows (h : runFor f n x = some z) (v : Memory α) :
    ∃ w, runFor (step read f) n (x,v) = some (z,w) := by
  induction n generalizing x v with
  | zero => cases h; exact ⟨_,rfl⟩
  | succ n ih =>
    rw [runFor] at h
    obtain ⟨y,hy,hz⟩ := Option.bind_eq_some_iff.mp h
    rw [runFor,step,hy,Option.map_some,Option.bind_some]
    exact ih hz _

theorem projects {v w : Memory α} (h : runFor (step read f) n (x,v) = some (z,w)) :
    runFor f n x = some z := by
  induction n generalizing x v with
  | zero => cases h; rfl
  | succ n ih =>
    rw [runFor,step] at h
    rw [runFor]
    cases he : f x with
    | none => rw [he] at h; cases h
    | some a =>
      rw [he] at h
      exact ih (x := a) h

theorem halts_iff (x : Config) (v : Memory α) : Halts (step read f) (x,v) ↔ Halts f x := by
  rw [UTMs.halts_iff,UTMs.halts_iff]
  constructor
  · rintro ⟨⟨z,w⟩,h,hz⟩
    obtain ⟨m,hm⟩ := runFor_of_reaches h
    exact ⟨z,reaches_of_runFor (projects _ _ hm),Option.map_eq_none_iff.mp hz⟩
  · rintro ⟨z,h,hz⟩
    obtain ⟨m,hm⟩ := runFor_of_reaches h
    obtain ⟨w,hw⟩ := follows read f hm v
    exact ⟨_,reaches_of_runFor hw,by rw [step,hz]; rfl⟩

theorem silent (h : Reaches (pause f) x y) (v : Memory α) :
    Reaches (step read f) (x,v) (y,v) := by
  induction h with
  | refl => exact .refl
  | @tail a b _ hab ih =>
    refine ih.tail ?_
    change pause f a = some b at hab
    change step read f (a,v) = some (b,v)
    rw [pause] at hab
    split at hab
    · cases hab
    · rename_i hn
      simp only [step,hab,Option.map_some,ite_eq_right (show ¬Event a from hn)]

theorem next (h : y ∈ nextFor f x) (v : Memory α) :
    Reaches (step read f) (x,v) (y,count read y v) := by
  obtain ⟨s,hs,hy⟩ := Part.mem_bind_iff.mp h
  obtain ⟨hr,hh⟩ := mem_eval.mp hs
  have he : f s = some y := Part.mem_ofOption.mp hy
  have hv : Event s := by
    by_contra hn
    rw [pause,ite_eq_right (show ¬(s.state = State.D ∧ s.tape.read = false) from hn),he] at hh
    cases hh
  refine (silent read f hr v).tail ?_
  change step read f (s,v) = _
  simp only [step,he,Option.map_some,ite_eq_left hv]

theorem refresh (h : y ∈ monitor f n x) (hn : 0 < n) (a : α) :
    Reaches (step read f) (x,some (a,n)) (y,read y.tape.right) := by
  induction n generalizing x with
  | zero => cases hn
  | succ n ih =>
    obtain ⟨u,hu,hy⟩ := Part.mem_bind_iff.mp h
    have hr := next read f hu (some (a,n+1))
    cases n with
    | zero =>
      have he : y = u := Part.mem_some_iff.mp hy
      subst y; exact hr
    | succ n =>
      rw [count,ite_eq_right (show ¬ n+1+1 ≤ 1 by omega),Nat.add_sub_cancel] at hr
      exact hr.trans (ih hy (by omega))

theorem retain {j : ℕ} (h : runFor f n x = some z) (a : α) (hn : monitor f j x = Part.none) :
    ∃ r, runFor (step read f) n (x,some (a,j)) = some (z,some (a,r)) := by
  induction n generalizing x j with
  | zero => cases h; exact ⟨_,rfl⟩
  | succ n ih =>
    have hj : j ≠ 0 := by
      rintro rfl
      have hh : x ∈ monitor f 0 x := Part.mem_some _
      rw [hn] at hh
      exact hh.choose.elim
    rw [runFor] at h
    obtain ⟨y,hy,hr⟩ := Option.bind_eq_some_iff.mp h
    rw [runFor,step,hy,Option.map_some,Option.bind_some]
    by_cases he : Event x
    · cases j with
      | zero => contradiction
      | succ j =>
        rw [at_event hy he] at hn
        have hj' : j ≠ 0 := by
          rintro rfl
          have hh : y ∈ monitor f 0 y := Part.mem_some _
          rw [hn] at hh
          exact hh.choose.elim
        rw [ite_eq_left he,count,ite_eq_right (show ¬j+1 ≤ 1 by omega),Nat.add_sub_cancel]
        exact ih hr hn
    · rw [(between hy he j).resolve_right hj] at hn
      rw [ite_eq_right he]; exact ih hr hn

end Recorder

end UTMs.Binary14.Watch

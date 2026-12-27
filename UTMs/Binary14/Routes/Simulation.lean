module

public import UTMs.Binary14.Routes.Local

/-!
# Refinement of the common return step

The refinement propagates all implicit right blanks. It preserves
the number of D0 events and specifies the number of moves spent
in each return for each of the twelve tables.
-/

@[expose] public section

namespace UTMs.Binary14.Route

open List State StateTransition Watch
open Compact.Padding (More extra)

theorem more_trans {x y z : Config} (h : More x y) (k : More y z) : More x z := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨j,rfl⟩ := k
  exact ⟨i+j, by simp [extra]⟩

theorem pad {T : Binary.Machine State} {x y u : Config} {i j n : ℕ} (h : More x y)
    (hu : runFor (logged T.step) n (x,i) = some (u,j)) :
    ∃ v, More u v ∧ runFor (logged T.step) n (y,i) = some (v,j) := by
  induction n generalizing x y i with
  | zero =>
    cases hu
    exact ⟨_,h,rfl⟩
  | succ n ih =>
    obtain ⟨k,rfl⟩ := h
    obtain ⟨m,hm⟩ := Compact.Padding.one T x k
    simp only [runFor,logged,hm,show Event (extra x k) = Event x from rfl] at hu ⊢
    cases hx : T.step x with
    | none => rw [hx] at hu; cases hu
    | some a =>
      rw [hx] at hu
      exact ih (x := a) (y := extra a m) ⟨m,rfl⟩ hu

theorem plain {f : Config → Option Config} {x y : Config} {n i j : ℕ}
    (h : runFor (logged f) n (x,i) = some (y,j)) : runFor f n x = some y := by
  induction n generalizing x i with
  | zero => cases h; rfl
  | succ n ih =>
    rw [runFor,logged] at h
    rw [runFor]
    cases he : f x with
    | none => rw [he] at h; cases h
    | some a =>
      rw [he] at h
      exact ih (x := a) h

theorem progress {α : Type} {f : α → Option α} {x y : α} {n : ℕ} (hn : 0 < n)
    (h : runFor f n x = some y) : Reaches₁ f x y := by
  cases n with
  | zero => cases hn
  | succ n =>
    rw [runFor] at h
    obtain ⟨a,ha,hy⟩ := Option.bind_eq_some_iff.mp h
    exact Relation.TransGen.trans_left (.single ha) (reaches_of_runFor hy)

def Aligned (p : Route) (x y : Config) := guarded x ∧ More (p.image x) y

variable {p : Route} {x y u : Config}

theorem init (p : Route) (t : Tape Bool) : p.Aligned ⟨L,t⟩ ⟨L,t⟩ :=
  ⟨⟨(fun h => nomatch h),fun h => nomatch h⟩,more_self _⟩

theorem stop (h : p.Aligned x y) (hx : core x = none) :
    p.tm.step y = none ∧ x.state = C := by
  obtain ⟨hg,n,rfl⟩ := h
  rcases dispatch p x hg with ⟨_,hs,hc⟩ | ⟨u,hu,_⟩
  · obtain ⟨_,he⟩ := Compact.Padding.one p.tm (p.image x) n
    rw [hs] at he
    exact ⟨he,hc⟩
  · rw [hx] at hu
    cases hu

theorem advance (h : p.Aligned x y) (hx : core x = some u) (i : ℕ) :
    ∃ v, p.Aligned u v ∧ runFor (logged p.tm.step) (p.cost x) (y,i) =
      some (v, if Event x then i+1 else i) := by
  rcases dispatch p x h.1 with ⟨hs,_⟩ | ⟨z,hz,hg,a,ha,hr⟩
  · rw [hx] at hs
    cases hs
  · rw [hx] at hz
    cases hz
    obtain ⟨v,hv,he⟩ := pad h.2 (hr i)
    exact ⟨v,⟨hg,more_trans ha hv⟩,he⟩

theorem respects (p : Route) : Respects core p.tm.step p.Aligned := by
  intro x y h
  cases hx : core x with
  | none => exact (stop h hx).1
  | some u =>
    obtain ⟨v,hv,he⟩ := advance h hx 0
    exact ⟨v,hv,progress (positive p x) (plain he)⟩

theorem logged_respects (p : Route) : Respects (logged core) (logged p.tm.step)
    (fun a b => p.Aligned a.1 b.1 ∧ a.2 = b.2) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ ⟨h,hi⟩
  change i = j at hi
  subst j
  simp only [logged]
  cases hx : core x with
  | none =>
    have he := (stop h hx).1
    simp only [he,Option.map_none]
  | some u =>
    obtain ⟨v,hv,he⟩ := advance h hx i
    exact ⟨(v,if Event x then i+1 else i),⟨hv,rfl⟩,progress (positive p x) he⟩

end UTMs.Binary14.Route

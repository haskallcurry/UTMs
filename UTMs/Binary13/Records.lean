module

public import UTMs.Binary13.Bars
public import UTMs.Binary14.Parity.Controller

/-!
# Scanning a list of records

The physical spare counts are private to the layout. Neither a
signal nor a state update consults them.
-/

@[expose] public section

namespace UTMs.Binary13.Plan

open List
open Binary14

abbrev Storage (α : Type) := List (α × ℕ)

def values {α : Type} (xs : Storage α) := xs.map Prod.fst

variable {σ α : Type} (P : Plan σ α)

def rack (r : ℕ) (p : Phase σ α) (xs : Storage α) : Line σ α :=
  xs.flatMap fun x => idle r x.2 p (.left x.1) (.right x.1)

def armed (r : ℕ) (s : σ) (xs : Storage α) : Line σ α :=
  xs.flatMap fun x => live r x.2 (.link s) (.left x.1) (.right x.1) (P.signal s x.1)

def active (r : ℕ) (s : σ) (xs : Storage α) : Line σ α :=
  xs.flatMap fun x => ready r x.2 (.sense s) (.left x.1) (.right x.1) (P.signal s x.1)

def notes (r : ℕ) (s : σ) (xs : Storage (α × Bool)) : Line σ α :=
  xs.flatMap fun x => idle r x.2 (.update s x.1.2) (.left x.1.1) (.right x.1.1)

def result (s : σ) (b : Bool) (x : α × Bool) := P.edit s x.1 x.2 b

def revise (s : σ) (b : Bool) (xs : Storage (α × Bool)) : Storage α :=
  xs.map fun x => (P.result s b x.1,x.2)

variable {P} (D : P.Hardware)

theorem rack_same (b : Bool) (p q : Phase σ α) (xs : Storage α)
    (hl : ∀ x, P.control p (.left x) b = put q (.left x))
    (hr : ∀ x, P.control p (.right x) b = put q (.right x)) :
    Cross D b (rack D.r p xs) b (rack D.r q xs) := by
  induction xs with
  | nil => exact Across.nil
  | cons x xs ih =>
    have h := rigid D b D.r x.2 p (.left x.1) (.right x.1)
    rw [hl,hr] at h
    exact h.append ih

theorem rack_arm (s : σ) (ho : P.order s = .scan) (xs : Storage α) :
    Cross D false (rack D.r (.start s) xs) false (P.armed D.r s xs) := by
  induction xs with
  | nil => exact Across.nil
  | cons x xs ih =>
    have h := rigid D false D.r x.2 (.start s) (.left x.1) (.right x.1)
    simp only [control,ho,arm] at h
    exact h.append ih

theorem rack_activate (s : σ) (xs : Storage α) :
    Cross D false (P.armed D.r s xs) false (P.active D.r s xs) := by
  induction xs with
  | nil => exact Across.nil
  | cons x xs ih =>
    exact (charged D false (P.signal s x.1) D.r x.2 (.link s)
      (.left x.1) (.right x.1)).append ih

theorem rack_read (s : σ) (b : Bool) (xs : Storage α) :
    let v := Parity.scan (P.signal s) b (values xs)
    ∃ ys, values ys = v.2 ∧ Cross D b (P.active D.r s xs) v.1 (notes D.r s ys) := by
  induction xs generalizing b with
  | nil => exact ⟨[],rfl,Across.nil⟩
  | cons x xs ih =>
    obtain ⟨ys,hy,h⟩ := ih (b ^^ P.signal s x.1)
    let k := (b && P.signal s x.1).toNat+x.2
    have hu := carry D b (P.signal s x.1) x.2 (.sense s) (.left x.1) (.right x.1)
    simp only [control,prior,Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at hu
    simp only [values,map_cons,Parity.scan] at *
    exact ⟨((x.1,b),k)::ys,by simp [hy],hu.append h⟩

theorem rack_update (s : σ) (b : Bool) (xs : Storage (α × Bool)) :
    Cross D b (notes D.r s xs) b (rack D.r (.fix (P.next s b)) (P.revise s b xs)) := by
  induction xs with
  | nil => exact Across.nil
  | cons x xs ih =>
    exact (rigid D b D.r x.2 (.update s x.1.2) (.left x.1.1) (.right x.1.1)).append ih

theorem revised (s : σ) (b : Bool) (xs : Storage (α × Bool)) :
    values (P.revise s b xs) = (values xs).map (P.result s b) := by
  simp only [values,revise,map_map]; rfl

end UTMs.Binary13.Plan

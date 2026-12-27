module

public import UTMs.Binary14.Compact.Table

/-!
# Smaller alphabets for the four-position machine

A plan assigns a positive class number to each retained label and
zero to each omitted one. Each class supplies a representative used
to generate the binary program. The checker verifies every retained
transition, including closure and the order of the children. An
untrusted search can supply the plan.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce

open List
open Compact (Rules)

structure Plan (α : Type) where
  last : ℕ
  code : ℕ → ℕ
  back : ℕ → α

namespace Plan

variable {α : Type} (p : Plan α) (T : Rules α)

abbrev Label := Fin (p.last+1)

def live (x : α) := p.code (T.number x) != 0

def project (x : α) : p.Label :=
  ⟨(p.code (T.number x) - 1) % (p.last+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

def rules : Rules p.Label where
  size := p.last+1
  number i := i
  label i := if h : i < p.last+1 then some ⟨i,h⟩ else none
  bound := Fin.isLt
  recover i := by rw [dite_eq_left i.isLt]
  move i := T.move (p.back i)
  write i q j := p.project T (T.write (p.back i) q j)

def covers (xs : List α) := xs.all (p.live T)

/-- A finite certificate for a potentially infinite simulation. -/
structure Valid (roots : List α) : Prop where
  start : p.covers T roots
  move : ∀ x, p.live T x → T.move (p.back (p.project T x)) = T.move x
  children : ∀ x, p.live T x → ∀ q < 4, p.covers T (T.out x q) ∧
    (p.rules T).out (p.project T x) q = (T.out x q).map (p.project T)

def row (x : α) :=
  !p.live T x ||
    (T.move (p.back (p.project T x)) == T.move x &&
      (range 4).all fun q => p.covers T (T.out x q) &&
        (p.rules T).out (p.project T x) q == (T.out x q).map (p.project T))

def check (roots : List α) :=
  p.covers T roots && (range T.size).all fun j =>
    match T.label j with
    | none => true
    | some x => p.row T x

theorem checked (roots : List α) (h : p.check T roots) : p.Valid T roots := by
  obtain ⟨hs,hc⟩ := Bool.and_eq_true_iff.mp h
  have hh (x : α) (hx : p.live T x) :
      T.move (p.back (p.project T x)) = T.move x ∧
      ∀ q < 4, p.covers T (T.out x q) ∧
        (p.rules T).out (p.project T x) q = (T.out x q).map (p.project T) := by
    have hr := List.all_eq_true.mp hc (T.number x) (mem_range.mpr (T.bound x))
    rw [T.recover] at hr
    change p.row T x = true at hr
    simpa [row,hx,all_eq_true] using hr
  exact ⟨hs,fun x hx => (hh x hx).1,fun x hx => (hh x hx).2⟩

variable [Inhabited α]

/-- Retain the original numbering in case a proposed plan fails validation. -/
def full (T : Rules α) : Plan α where
  last := T.size - 1
  code := Nat.succ
  back i := (T.label i).getD default

theorem full_live (x : α) : (full T).live T x := by simp [full,live]

theorem full_back (x : α) : (full T).back ((full T).project T x) = x := by
  have hx := T.bound x
  simp only [full,project,Nat.succ_sub_one]
  rw [Nat.mod_eq_of_lt (by omega),T.recover]; rfl

theorem full_valid (roots : List α) : (full T).Valid T roots := by
  have h (xs : List α) : (full T).covers T xs := by simp [covers,all_eq_true,full_live]
  refine ⟨h _,fun x _ => by rw [full_back],?_⟩
  intro x _ q _
  refine ⟨h _,?_⟩
  simp only [Rules.out,rules,full_back,map_map,Function.comp_def]

def choose (roots : List α) := if p.check T roots && decide (p.last < T.size) then p else full T

theorem choose_valid (roots : List α) : (p.choose T roots).Valid T roots := by
  unfold choose
  split
  · rename_i h
    exact p.checked T roots (Bool.and_eq_true_iff.mp h).1
  · exact full_valid T roots

theorem choose_size (roots : List α) : ((p.choose T roots).rules T).size ≤ T.size := by
  change (p.choose T roots).last+1 ≤ T.size
  have hh := T.bound default
  unfold choose
  split
  · rename_i h
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  · change T.size-1+1 ≤ T.size; omega

end Plan

end UTMs.Binary14.Reduce

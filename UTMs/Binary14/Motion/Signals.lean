module

public import UTMs.Binary14.Motion.Columns
public import UTMs.Binary14.Compact.Controller

/-!
# Number of true signals in a complete child code

The address and its complement contribute k+1 true signals.
The remaining contribution is four times the shift code. Thus a
complete lookup region needs only one child shift per address.
-/

@[expose] public section

namespace UTMs.Binary14.Motion.Columns

open List
open Compact (Rules address bit ctl rules Atom)

theorem addresses (k x : ℕ) :
    (address k x false).count true + (address k x true).count true = k+1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have hh := ih (x%2^k)
    rw [address,address,count_cons,count_cons]
    by_cases h : 2^k ≤ x <;> simp [bit,h] <;> omega

variable {α : Type} (T : Rules α) (l : ℕ)

theorem controls (a : Counter.Shift) :
    (ctl a 0).toNat + (ctl a 1).toNat + (ctl a 2).toNat +
      (ctl a 3).toNat + (ctl a 4).toNat + (ctl a 5).toNat +
      (ctl a 6).toNat + (ctl a 7).toNat = 4*a.code := by
  cases a <;> rfl

theorem count_bit (b : Bool) (xs : Bits) :
    (b :: xs).count true = b.toNat + xs.count true := by
  rw [count_cons,Nat.add_comm]
  cases b <;> rfl

theorem contribution (x : α) :
    total 8 (fun g => (T.code x g).count true) = T.k+1+4*(T.move x).code := by
  have ha := addresses T.k (T.number x)
  have hc := controls (T.move x)
  simp only [total,show range 8 = [0,1,2,3,4,5,6,7] by rfl,map_cons,map_nil,sum_cons,
    sum_nil,Rules.code,count_append,count_bit,count_nil,Bool.toNat_false]
  omega

def units (j : ℕ) :=
  match T.label j with
  | none => 0
  | some x =>
    let k := Compact.recoverGrid (T.move x) l
    T.k+1+4*(T.move (T.write x ((7-k)%4) (k/4))).code

theorem units_ok (j : ℕ) : total 8 (signals T l j) = units T l j := by
  unfold signals units
  cases T.label j with
  | none => simp [total]
  | some x => exact contribution T _

def population :=
  total (T.size-1) (fun i => units T l (i+1)) +
  total 8 (fun g => (T.r-T.u*g)*signals T l 0 g)

theorem population_ok (h : ∀ j ≥ T.size, T.label j = none) : ones T l = population T l := by
  rw [by_address _ _ h,population]
  simp only [units_ok]

variable (G : Genera.Grammar α) (mark : α → Bool) [DecidableEq α]

theorem outside (j : ℕ) (hj : (rules G mark).size ≤ j) :
    (rules G mark).label j = none := by
  change 5+21*G.letters.length ≤ j at hj
  change Compact.label G j = none
  rw [Compact.label,dite_eq_right (by omega),getElem?_eq_none (by omega)]
  rfl

def build (T : Rules α) := (range 7).map fun i => fromOnes T i (population T i)

theorem build_ok : build (rules G mark) = cache (rules G mark) := by
  unfold build cache
  apply map_congr_left
  intro i _
  rw [area_count,population_ok _ _ (outside G mark)]

end UTMs.Binary14.Motion.Columns

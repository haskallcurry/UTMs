module

public import UTMs.Binary14.Motion.Pairs

/-!
# Counting by parent address

Within a column group g the lookup row index i recovers the address
r+ug-i with truncated subtraction. Every positive valid address occurs
once. Address zero occurs r-ug times. Interchanging the sums allows
us to count an entire child code at once, including its complementary
address, for each positive address.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open List
open Compact (Rules)

namespace Columns

def total (n : ℕ) (f : ℕ → ℕ) := ((range n).map f).sum

theorem total_add (n : ℕ) (f g : ℕ → ℕ) :
    total n (fun i => f i + g i) = total n f + total n g := sum_map_add

theorem total_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    total n f = total n g :=
  congrArg List.sum (map_congr_left (fun i hi => h i (mem_range.mp hi)))

theorem total_succ (n : ℕ) (f : ℕ → ℕ) : total (n+1) f = total n f + f n := by
  simp only [total,range_succ,map_append,sum_append,map_singleton,sum_singleton]

theorem swap (n m : ℕ) (f : ℕ → ℕ → ℕ) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total_succ,ih,total_add]

theorem countdown (n : ℕ) (f : ℕ → ℕ) :
    total n (fun i => f (n-i)) = total n (fun i => f (i+1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_succ n (fun i => f (i+1)),← ih,Nat.add_comm (total n _)]
    simp only [total,range_succ_eq_map,Nat.sub_zero,map_cons,sum_cons,map_map,
      Function.comp_def,Nat.succ_sub_succ_eq_sub]

theorem cutoff (n m : ℕ) (f : ℕ → ℕ) (hm : m ≤ n) (hf : ∀ i > m, f i = 0) :
    total n (fun i => f (i+1)) = total m (fun i => f (i+1)) := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ i hi ih => rw [total_succ,ih,hf (i+1) (by omega),Nat.add_zero]

theorem recover (n a m : ℕ) (f : ℕ → ℕ) (hm : m ≤ a) (ha : a ≤ n)
    (hf : ∀ i > m, f i = 0) :
    total n (fun i => f (a-i)) = total m (fun i => f (i+1)) + (n-a)*f 0 := by
  have he : total n (fun i => f (a-i)) =
      total a (fun i => f (a-i)) + (n-a)*f 0 := by
    rw [total,← Nat.add_sub_of_le ha,range_add,map_append,sum_append,map_map]
    simp only [Function.comp_def, Nat.sub_eq_zero_of_le (Nat.le_add_right _ _),
      map_const',sum_replicate_nat,length_range,Nat.add_sub_cancel_left]
    rfl
  rw [he,countdown,cutoff a m f hm hf]

variable {α : Type} (T : Rules α) (l : ℕ)

/-- Number of true signals from one address in one column group. -/
def signals (j g : ℕ) :=
  match T.label j with
  | none => 0
  | some x =>
    let k := Compact.recoverGrid (T.move x) l
    (T.code (T.write x ((7-k)%4) (k/4)) g).count true

theorem row (i : ℕ) :
    (T.bits l i).count true = total 8 (fun g => signals T l (T.r + T.u*g - i) g) := by
  rw [Rules.bits,Compact.columns,count_append,count_replicate,count_flatMap]
  simp
  apply total_congr
  intro g _
  simp only [Function.comp_apply,Rules.ask,signals]
  cases T.label (T.r + T.u*g - i)
  · rw [count_replicate]; rfl
  · rfl

theorem group (h : ∀ j ≥ T.size, T.label j = none) (g : ℕ) (hg : g < 8) :
    total (2*T.r) (fun i => signals T l (T.r + T.u*g - i) g) =
      total (T.size-1) (fun i => signals T l (i+1) g) + (T.r-T.u*g)*signals T l 0 g := by
  have hu : T.u*g ≤ T.r := by
    rw [Rules.r,Nat.mul_comm T.u]
    exact Nat.mul_le_mul_right _ (by omega)
  have ht : T.size ≤ T.r := by
    have := Nat.le_pow_clog (show 1 < 2 by decide) ((T.size+7)/8)
    unfold Rules.r Rules.u Rules.rank; omega
  have hf : ∀ i > T.size-1, signals T l i g = 0 := by
    intro i hi
    rw [signals,h _ (by omega)]
  rw [recover (2*T.r) (T.r+T.u*g) (T.size-1) (fun i => signals T l i g)
    (by omega) (by omega) hf,show 2*T.r-(T.r+T.u*g) = T.r-T.u*g by omega]

theorem by_address (h : ∀ j ≥ T.size, T.label j = none) :
    ones T l = total (T.size-1) (fun i => total 8 (signals T l (i+1))) +
      total 8 (fun g => (T.r-T.u*g)*signals T l 0 g) := by
  rw [ones,← range_eq_range']
  change total (2*T.r) _ = _
  rw [total_congr (fun i _ => row T l i),swap _ _
      (fun i g => signals T l (T.r+T.u*g-i) g),total_congr (group T l h),total_add,
    swap _ _ (fun g i => signals T l (i+1) g)]

end Columns

end UTMs.Binary14.Motion

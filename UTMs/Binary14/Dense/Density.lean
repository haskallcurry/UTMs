module

public import UTMs.Binary14.Dense.Runs
public import UTMs.Binary14.Motion.Signals

/-!
# Counting the address bits across all seven strips

A parent needs at most five of the seven output strips. In each one
the address bits and their complements together contribute k+1 ones.
The extra control at the end of the first group adds at most one.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact Motion.Columns

theorem total_le {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i ≤ g i) :
    total n f ≤ total n g := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [total_succ,total_succ]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem total_const (n k : ℕ) : total n (fun _ => k) = k*n := by
  simp [total,map_const',Nat.mul_comm]

theorem total_mul (n k : ℕ) (f : ℕ → ℕ) :
    total n (fun i => k*f i) = k*total n f := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total_succ,total_succ n f,ih,Nat.mul_add]

def active (a : Counter.Shift) (l : ℕ) : ℕ := if select a (recoverGrid a l) = l then 1 else 0

theorem at_most_five (a : Counter.Shift) : total 7 (active a) ≤ 5 := by cases a <;> decide

def high (k : ℕ) (y : Option Mark) :=
  (column k 0 y).count true + (column k 7 y).count true

theorem high_none (k : ℕ) : high k none = 0 := by simp [high,column,count_replicate]

theorem high_some (k : ℕ) (y : Mark) : high k (some y) ≤ k+2 := by
  have ha := addresses k y.number
  have : [ctl y.shift 0].count true ≤ 1 := count_le_length
  rw [high,column,column,Mark.code,Mark.code,count_append]
  omega

variable {α : Type} (T : Rules α)

theorem by_parent (i k : ℕ) : total 7 (fun l => high k (ask T l i)) ≤ (k+2)*5 := by
  cases h : T.label (last T-i) with
  | none =>
    simp only [ask,h,bind,Option.bind,high_none,total_const,Nat.zero_mul,Nat.zero_le]
  | some x =>
    refine le_trans (b := total 7 (fun l => (k+2)*active (T.move x) l)) (total_le ?_) ?_
    · intro l _
      simp only [ask,h,bind,Option.bind,active]
      split
      · rw [Nat.mul_one]; exact high_some _ _
      · rw [high_none,Nat.mul_zero]
    · rw [total_mul]
      exact Nat.mul_le_mul_left _ (at_most_five _)

def Book.addressWeight (b : Book) (l : ℕ) := (b.piece l 0).ink+(b.piece l 7).ink

theorem by_strip (l : ℕ) :
    (book T).addressWeight l = total (book T).shape.n
      (fun i => high (book T).shape.k (ask T l i)) := by
  rw [Book.addressWeight,piece_weight,piece_weight,high_sum]
  simp only [answers,entries,map_map,total,Function.comp_def]
  rfl
where
  high_sum (k n : ℕ) :
      total n (fun i => high k (ask T l i)) =
      total n (fun i => (column k 0 (ask T l i)).count true) +
        total n (fun i => (column k 7 (ask T l i)).count true) := total_add _ _ _

theorem address_bound : total 7 (book T).addressWeight ≤
    ((book T).shape.k+2)*5*(book T).shape.n := by
  rw [total_congr (fun l _ => by_strip T l),Motion.Columns.swap _ _
    (fun l i => high (book T).shape.k (ask T l i)),← total_const]
  exact total_le fun i _ => by_parent T i _

end UTMs.Binary14.Dense

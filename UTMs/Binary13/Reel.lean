module

public import UTMs.Binary13.Flow
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Sampling a repeated word

A slot has U bits. A copy contains N slots and has even zero parity.
Three bits before each slot boundary the parity is odd. At offset k
a probe into slot s therefore reads slot s−k, with wrap at N.
-/

@[expose] public section

namespace UTMs.Binary13

open List

structure Reel (U N : ℕ) (x : List Bool) : Prop where
  size : 3 ≤ U
  len : x.length = N*U
  even : zeros x = false
  fence : ∀ i, 0 < i → i ≤ N → phase x (i*U-3) = true

def tailAt (U N : ℕ) (x : List Bool) (k : ℕ) := x.drop ((N-k)*U-3)

def wrap (N k s : ℕ) := if k ≤ s then s-k else N-k+s

variable {U N k s : ℕ} {a x : List Bool}

theorem wrap_lt (hk : k < N) (hs : s < N) : wrap N k s < N := by
  unfold wrap; split <;> omega

theorem slot_pos {k : ℕ} (h : 3 ≤ U) (hk : 0 < k) : 3 ≤ k*U :=
  h.trans (by simpa using Nat.mul_le_mul_right U hk)

theorem slot_le (h : k ≤ N) : k*U ≤ N*U := Nat.mul_le_mul_right U h

theorem slot_lt {i j : ℕ} (h : k < N) (hi : i < U) : k*U+i < N*U+j := by
  have he := slot_le (U := U) h
  rw [Nat.succ_mul] at he
  omega

theorem slot_strict (h : k < N) (hi : 3 ≤ U) : k*U + 3 ≤ N*U := by
  have he := slot_le (U := U) h
  rw [Nat.succ_mul] at he
  omega

namespace Reel

variable (R : Reel U N x)
include R

theorem lag (hk : k < N) : Lag (k*U) (tailAt U N x k) := by
  apply lag_of_drop _ (R.fence _ (by omega) (by omega)) R.even
  have := slot_strict hk R.size
  rw [R.len,Nat.sub_mul]
  omega

theorem sample {i : ℕ} (hk : k < N) (ha : Lag (k*U) a) (hv : s < k → a = tailAt U N x k)
    (hi : i < U) :
    phase (a ++ x) (3+s*U+i) = !phase x (wrap N k s * U+i) := by
  rw [wrap]
  split
  next h => apply phase_lag ha; have := slot_le (U := U) h; rw [Nat.sub_mul]; omega
  next h =>
    have hs : s < k := by omega
    rw [phase_left a x (by
      have := slot_lt (U := U) (j := 0) hs hi
      rw [ha.1]; omega),hv hs,tailAt]
    have hp := phase_drop x ((N-k)*U-3) (3+s*U+i)
    rw [R.fence _ (by omega) (by omega),Bool.true_xor,
      show (N-k)*U-3+(3+s*U+i) = (N-k+s)*U+i by
        have := slot_pos R.size (show 0 < N-k by omega)
        rw [Nat.add_mul]; omega] at hp
    rw [hp,Bool.not_not]

end Reel

/-- Concatenation of n copies. -/
def copies (n : ℕ) (x : List Bool) := (replicate n x).flatten

@[simp] theorem copies_zero (x : List Bool) : copies 0 x = [] := rfl
@[simp] theorem copies_one (x : List Bool) : copies 1 x = x := by simp [copies]
theorem copies_succ (n : ℕ) (x : List Bool) : copies (n+1) x = x ++ copies n x := by
  rw [copies,replicate_succ,flatten_cons]; rfl

theorem copies_add (n m : ℕ) (x : List Bool) : copies (n+m) x = copies n x ++ copies m x := by
  rw [copies,replicate_add,flatten_append]; rfl

theorem copies_succ' (n : ℕ) (x : List Bool) : copies (n+1) x = copies n x ++ x := by
  rw [copies_add,copies_one]

@[simp] theorem copies_length (n : ℕ) (x : List Bool) : (copies n x).length = n*x.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [copies_succ,length_append,ih,Nat.succ_mul,Nat.add_comm]

@[simp] theorem raw_copies (n : ℕ) (x : List Bool) : raw (copies n x) = copies n (raw x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ,raw_append,ih,← copies_succ]

theorem zeros_copies {x : List Bool} (h : zeros x = false) (n : ℕ) : zeros (copies n x) = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ,zeros_append,h,ih]; rfl

end UTMs.Binary13

module

public import UTMs.Binary14.Access.Packing

/-!
# Parity of a finite range of positions
-/

@[expose] public section

namespace UTMs.Binary14.Access

def parity : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n+1, f => parity n f ^^ f n

namespace parity

variable {m n : ℕ} {f g : ℕ → Bool}

theorem congr (h : ∀ i < n, f i = g i) : parity n f = parity n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity, parity, h n (by omega), ih (fun i hi => h i (by omega))]

@[simp] theorem zero (f : ℕ → Bool) : parity 0 f = false := rfl
theorem succ (n : ℕ) (f : ℕ → Bool) : parity (n+1) f = (parity n f ^^ f n) := rfl

@[simp] theorem all_false (n : ℕ) : parity n (fun _ => false) = false := by
  induction n <;> simp [parity, *]

theorem empty (h : ∀ i < n, f i = false) : parity n f = false :=
  (congr h).trans (all_false _)

theorem const (n : ℕ) (b : Bool) : parity n (fun _ => b) = (decide (n%2 = 1) && b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [parity, ih]
    by_cases h : n%2 = 1
    · simp [h, show (n+1)%2 ≠ 1 by omega]
    · simp [h, show (n+1)%2 = 1 by omega]

theorem add (m n : ℕ) (f : ℕ → Bool) :
    parity (m+n) f = (parity m f ^^ parity n (fun i => f (m+i))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, parity, ih, succ n, Bool.xor_assoc]

theorem cons (n : ℕ) (f : ℕ → Bool) :
    parity (n+1) f = (f 0 ^^ parity n (fun i => f (i+1))) := by
  rw [Nat.add_comm n 1, add]
  simp [parity, Nat.add_comm]

theorem and (b : Bool) (n : ℕ) (f : ℕ → Bool) :
    parity n (fun i => b && f i) = (b && parity n f) := by cases b <;> simp

theorem xor (n : ℕ) (f g : ℕ → Bool) :
    parity n (fun i => f i ^^ g i) = (parity n f ^^ parity n g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [parity, ih, parity, parity, Bool.xor_assoc, Bool.xor_assoc,
      Bool.xor_left_comm (parity n g)]

theorem group (m n : ℕ) (f : ℕ → Bool) :
    parity (m*n) f = parity m (fun i => parity n (fun j => f (i*n+j))) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, add, ih, succ m]

theorem reverse (n : ℕ) (f : ℕ → Bool) :
    parity n (fun i => f (n-1-i)) = parity n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cons, succ n f, Bool.xor_comm _ (f n)]
    simp only [Nat.add_sub_cancel, Nat.sub_zero]
    congr 1
    rw [← ih]
    apply congr
    intro i hi
    rw [show n-(i+1) = n-1-i by omega]

/-- On a complete low block the only mask selecting an odd number of
positions is the all-one mask. -/
theorem full {d y : ℕ} (hy : y < 2^d) :
    parity (2^d) (fun i => covers i y) = (y == 2^d-1) := by
  induction d generalizing y with
  | zero =>
    have : y = 0 := by simp at hy; omega
    rw [this]; rfl
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_two] at hy ⊢
    rw [add]
    by_cases h : y < 2^d
    · have he : parity (2^d) (fun i => covers (2^d+i) y) =
          parity (2^d) (fun i => covers i y) := by
        apply congr
        intro i hi
        simpa [covers] using covers_split h hi 1 0
      rw [he, Bool.xor_self]
      exact (beq_eq_false_iff_ne.mpr (by omega : y ≠ 2^d+2^d-1)).symm
    · have hz : parity (2^d) (fun i => covers i y) = false := by
        apply empty
        intro i hi
        have := Nat.and_lt_two_pow y hi
        simp only [covers, beq_eq_false_iff_ne, Nat.and_comm i]
        omega
      have hj : y-2^d < 2^d := by omega
      have he : parity (2^d) (fun i => covers (2^d+i) y) =
          parity (2^d) (fun i => covers i (y-2^d)) := by
        apply congr
        intro i hi
        simpa only [Nat.mul_one, Nat.add_sub_of_le (by omega : 2^d ≤ y),
          show covers 1 1 = true by rfl, Bool.true_and] using covers_split hj hi 1 1
      rw [hz, Bool.false_xor, he, ih hj]
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]; omega

end parity

end UTMs.Binary14.Access

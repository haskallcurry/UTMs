module

public import UTMs.Binary14.Access.Sum

/-!
# Evaluating 32 parity conditions in parallel

For the fixed words the low part of each address contributes to one
of 32 possible high-part tests. Store the parities as the low bits
of a natural number. Taking the dot product applies a particular test.
-/

@[expose] public section

namespace UTMs.Binary14.Access

def foldBits (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n+1, acc => foldBits f n (acc ^^^ f n)

def bits (n : ℕ) (f : ℕ → ℕ) := foldBits f n 0

theorem foldBits_eq (n : ℕ) (f : ℕ → ℕ) (acc : ℕ) :
    foldBits f n acc = (bits n f ^^^ acc) := by
  induction n generalizing acc with
  | zero => simp [bits, foldBits]
  | succ n ih =>
    have he : bits (n+1) f = (bits n f ^^^ f n) := by
      rw [bits, foldBits, Nat.zero_xor, ih]
    rw [foldBits, ih, he, Nat.xor_assoc, Nat.xor_comm acc]

theorem bits_succ (n : ℕ) (f : ℕ → ℕ) :
    bits (n+1) f = (bits n f ^^^ f n) := by
  rw [bits, foldBits, Nat.zero_xor, foldBits_eq]

theorem bits_test (n : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (bits n f).testBit k = parity n (fun i => (f i).testBit k) := by
  induction n with
  | zero => simp [bits, foldBits]
  | succ n ih => rw [bits_succ, Nat.testBit_xor, ih, parity.succ]

@[inline] def basis (i : ℕ) := 1 <<< i

theorem basis_test (i k : ℕ) : (basis i).testBit k = decide (i = k) := by
  rw [basis, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem parity_single {i n : ℕ} (hi : i < n) (f : ℕ → Bool) :
    parity n (fun k => decide (i=k) && f k) = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [parity.succ]
    by_cases h : i = n
    · subst i
      rw [parity.empty (by intro j hj; simp [show n ≠ j by omega])]
      simp
    · rw [ih (by omega)]
      simp [h]

def dot (u v : ℕ) := parity 32 (fun i => (u &&& v).testBit i)

theorem dot_zero (v : ℕ) : dot 0 v = false := by simp [dot]
theorem dot_zero' (v : ℕ) : dot v 0 = false := by simp [dot]

theorem dot_xor (u v h : ℕ) : dot (u ^^^ v) h = (dot u h ^^ dot v h) := by
  simp only [dot, Nat.and_xor_distrib_right, Nat.testBit_xor]
  exact parity.xor _ _ _

theorem dot_basis {i : ℕ} (hi : i < 32) (h : ℕ) : dot (basis i) h = h.testBit i := by
  simp only [dot, Nat.testBit_and, basis_test]
  exact parity_single hi _

theorem dot_sum (n : ℕ) (f : ℕ → ℕ) (h : ℕ) :
    dot (bits n f) h = parity n (fun i => dot (f i) h) := by
  induction n with
  | zero => exact dot_zero h
  | succ n ih => rw [bits_succ, dot_xor, ih, parity.succ]

def finish (v : ℕ) := parity 32 (fun i => v.testBit i)

theorem finish_sum (n : ℕ) (f g : ℕ → ℕ) :
    finish (bits n (fun i => f i &&& g i)) = parity n (fun i => dot (f i) (g i)) := by
  induction n with
  | zero => simp [finish, bits, foldBits]
  | succ n ih =>
    rw [bits_succ, parity.succ, ← ih]
    simp only [finish, Nat.testBit_xor, dot]
    exact parity.xor _ _ _

end UTMs.Binary14.Access

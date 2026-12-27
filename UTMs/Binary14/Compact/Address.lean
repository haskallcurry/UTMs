module

public import UTMs.Binary14.Compact.Tile
public import UTMs.Binary14.Compact.Table

/-!
# Binary addressing

Read the high bits first, halving the pulse weight after each bit.
One copy of the address shifts the lookup region by x rows. The
complementary address at the end cancels exactly that shift.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List

/-- Only the first bit of each bit and complement pair is needed. -/
def signal (m n : ℕ) := cmds (2*m) ++ cmds n ++ idle 1

theorem signal_ok (m n : ℕ) (b : Bool) :
    Build (signal m n) (dual b) (pulse m b ++ replicate n false) (2*m+n) := by
  have h := (print_pair m n b).append (skip [!b])
  rw [append_nil, Nat.add_zero] at h
  exact h

def bit (k x : ℕ) (f : Bool) := decide (2^k ≤ x) ^^ f

/-- The extra constant bit gives a total weight exactly one power of two. -/
def address (k x : ℕ) (f : Bool) : Bits :=
  match k with
  | 0 => [f]
  | k+1 => bit k x f :: address k (x%2^k) f

def scan (k w : ℕ) : Bits :=
  match k with
  | 0 => signal w 0
  | k+1 => signal (2^k*w) 0 ++ scan k w

def wake (k w x : ℕ) (f : Bool) : Bits :=
  match k with
  | 0 => pulse w f
  | k+1 => pulse (2^k*w) (bit k x f) ++ wake k w (x%2^k) f

@[simp] theorem address_length (k x : ℕ) (f : Bool) : (address k x f).length = k+1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [address, length_cons, ih]

theorem scan_ok (k w x : ℕ) (f : Bool) :
    Build (scan k w) (coded (address k x f)) (wake k w x f) (2*(2^k*w)) := by
  induction k generalizing x with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul]
    simpa only [replicate_zero, append_nil, Nat.add_zero] using! signal_ok w 0 f
  | succ k ih =>
    rw [address, scan, wake, coded, flatMap_cons, ← coded, Nat.pow_succ, Nat.mul_comm _ 2,
      Nat.mul_assoc 2, show 2*(2*(2^k*w)) = 2*(2^k*w)+2*(2^k*w) by omega]
    have h := (signal_ok (2^k*w) 0 (bit k x f)).append (ih (x%2^k))
    simpa only [replicate_zero, append_nil, Nat.add_zero] using! h


theorem wake_length (k w x : ℕ) (hx : x < 2^k) :
    (wake k w x false).length = 2^k*w + x*w ∧
    (wake k w x true).length + x*w = 2*(2^k*w) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by omega
    subst x
    simp [wake, pulse]
  | succ k ih =>
    rw [Nat.pow_succ] at hx
    rw [wake, wake, length_append, length_append, Nat.pow_succ, Nat.mul_comm _ 2,
      Nat.mul_assoc 2]
    by_cases h : 2^k ≤ x
    · have h' : x - 2^k < 2^k := by omega
      obtain ⟨hl, hr⟩ := ih (x-2^k) h'
      have he : x*w = (x-2^k)*w + 2^k*w := by rw [← Nat.add_mul, Nat.sub_add_cancel h]
      simp only [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt h', bit, h, decide_true,
        Bool.true_xor, Bool.not_false, Bool.not_true, pulse, Bool.false_eq_true,
        ↓reduceIte, length_replicate]
      omega
    · obtain ⟨hl, hr⟩ := ih x (by omega)
      simp only [Nat.mod_eq_of_lt (show x < 2^k by omega), bit, h, decide_false,
        Bool.false_xor, pulse, Bool.false_eq_true, ↓reduceIte, length_replicate]
      omega

end UTMs.Binary14.Compact

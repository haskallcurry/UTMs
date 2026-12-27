module

public import UTMs.Binary14.Program

/-!
# An individual bit of the packed program

Number positions from zero. Packed bit i is the XOR of all command bits
at positions j containing every set bit of i. This formula applies to
the divide-and-conquer encoder used in both binary compilers.
-/

@[expose] public section

namespace UTMs.Binary14.Access

open List Grill13

@[inline] def covers (j i : ℕ) := (j &&& i) == i

/-- XOR the selected bits of a word starting at absolute position a. -/
def selected (i : ℕ) : ℕ → List Bool → Bool
  | _, [] => false
  | a, b :: w => (b && covers a i) ^^ selected i (a+1) w

theorem selected_append (i a : ℕ) (u v : List Bool) :
    selected i a (u ++ v) = (selected i a u ^^ selected i (a+u.length) v) := by
  induction u generalizing a with
  | nil => simp [selected]
  | cons b bs ih =>
    rw [cons_append, selected, ih, selected, length_cons, Bool.xor_assoc]
    rw [show a+1+bs.length = a+(bs.length+1) by omega]

theorem selected_zip (i a : ℕ) (u v : List Bool) (h : u.length = v.length) :
    selected i a (zipWith (· ^^ ·) u v) = (selected i a u ^^ selected i a v) := by
  induction u generalizing a v with
  | nil => have : v = [] := by simpa using h.symm
           simp [this, selected]
  | cons b bs ih =>
    cases v with
    | nil => simp at h
    | cons c cs =>
      simp only [length_cons, Nat.succ.injEq] at h
      rw [zipWith_cons_cons, selected, ih _ _ h, selected, selected]
      have hxor : ((b ^^ c) && covers a i) = ((b && covers a i) ^^ (c && covers a i)) := by
        cases covers a i <;> simp
      rw [hxor, Bool.xor_assoc, Bool.xor_assoc,
        Bool.xor_left_comm (c && covers a i)]

theorem covers_split {d i j : ℕ} (hi : i < 2^d) (hj : j < 2^d) (q t : ℕ) :
    covers (2^d*q+j) (2^d*t+i) = (covers q t && covers j i) := by
  have hp := Nat.two_pow_pos d
  have he (m n : ℕ) :
      m = n ↔ (m/2^d = n/2^d ∧ m%2^d = n%2^d) := by
    refine ⟨fun h => by rw [h]; exact ⟨rfl,rfl⟩, ?_⟩
    rintro ⟨h₁,h₂⟩
    exact (Nat.div_add_mod m (2^d)).symm.trans (by rw [h₁,h₂,Nat.div_add_mod])
  apply Bool.eq_iff_iff.mpr
  simp only [covers, beq_iff_eq, Bool.and_eq_true]
  rw [he (_ &&& _) _, Nat.and_mod_two_pow, Nat.and_div_two_pow]
  simp [Nat.mul_add_div hp, Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj]

theorem selected_split {d i a : ℕ} (hi : i < 2^d) (q t : ℕ) (w : List Bool)
    (hw : a+w.length ≤ 2^d) :
    selected (2^d*t+i) (2^d*q+a) w = (covers q t && selected i a w) := by
  induction w generalizing a with
  | nil => simp [selected]
  | cons b bs ih =>
    rw [length_cons] at hw
    rw [selected, covers_split hi (by omega : a < 2^d), Nat.add_assoc, ih (by omega), selected]
    cases covers q t <;> simp

/-- Adding an arbitrary complete block to the start position selects the
same low bits whenever the high mask is zero. -/
theorem selected_high {d i : ℕ} (hi : i < 2^d) (q t : ℕ) (w : List Bool)
    (hw : w.length = 2^d) :
    selected (2^d*t+i) (2^d*q) w = (covers q t && selected i 0 w) :=
  selected_split (a := 0) hi q t w (by omega)

theorem packed_bit {d i : ℕ} {w : List Bool} (h : w.length = 2^d) (hi : i < 2^d) :
    (encode d w)[i]? = some (selected i 0 w) := by
  induction d generalizing i w with
  | zero =>
    have : i = 0 := by simp at hi; omega
    obtain ⟨b, rfl⟩ := length_eq_one_iff.mp h
    simp [this, encode, selected, covers]
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_two] at h hi
    have hu : (w.take (2^d)).length = 2^d := by simp [h]
    have hv : (w.drop (2^d)).length = 2^d := by simp [h]
    have hz : (zipWith (· ^^ ·) (w.take (2^d)) (w.drop (2^d))).length = 2^d := by
      rw [length_zipWith, hu, hv, min_self]
    have ha := selected_append i 0 (w.take (2^d)) (w.drop (2^d))
    rw [take_append_drop, Nat.zero_add, hu] at ha
    rw [encode, ha]
    by_cases hlt : i < 2^d
    · have h₁ := selected_high hlt 1 0 _ hv
      simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, show covers 1 0 = true by rfl,
        Bool.true_and] at h₁
      rw [getElem?_append_left (by rw [packed_length hz]; exact hlt), ih hz hlt,
        selected_zip _ _ _ _ (hu.trans hv.symm), h₁]
    · have hj : i-2^d < 2^d := by omega
      have h₀ := selected_high hj 0 1 _ hu
      have h₁ := selected_high hj 1 1 _ hv
      simp only [Nat.mul_one, Nat.mul_zero, Nat.add_sub_of_le (by omega : 2^d ≤ i),
        show covers 0 1 = false by rfl, show covers 1 1 = true by rfl, Bool.true_and,
        Bool.false_and] at h₀ h₁
      rw [getElem?_append_right (by rw [packed_length hz]; omega), packed_length hz,
        ih hv hj, h₀, h₁, Bool.false_xor]

end UTMs.Binary14.Access

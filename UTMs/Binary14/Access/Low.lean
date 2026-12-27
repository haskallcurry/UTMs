module

public import UTMs.Binary14.Access.High

/-!
# Grouping the low bits

Within a group of J tiles, d is the bit offset. For an even mask a set
instruction bit toggles two contributions at adjacent rows. Each term
passes the low-bit test now and leaves one high-bit test for the group.
-/

@[expose] public section

namespace UTMs.Binary14.Access

@[inline] def lowTerm (J a x d e : ℕ) :=
  let v := a+d+e
  let i := d/J
  if covers (v%J) x then basis (if v/J = i then i else i+16) else 0

@[inline] def low (J a x y d : ℕ) :=
  if covers (d%J) y then lowTerm J a x d 0 ^^^ lowTerm J a x d 1 else 0

def test (a b x y k : ℕ) :=
  covers (b+k) y && (covers (a+k) x ^^ covers (a+k+1) x)

variable {ℓ J d e : ℕ}

theorem split_add (a x t u : ℕ) (hJ : J = 2^ℓ) :
    covers (a+J*t+u) x =
      (covers (a/J+t+(a%J+u)/J) (x/J) && covers ((a%J+u)%J) (x%J)) := by
  have hp : J > 0 := hJ ▸ Nat.two_pow_pos _
  have h : a+J*t+u = a%J+u + J*(a/J+t) := by
    rw [Nat.mul_add]
    have := Nat.div_add_mod a J
    omega
  rw [covers_div _ _ hJ, h, Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left,
    Nat.add_comm ((a%J+u)/J)]

theorem quotient (a : ℕ) (hp : J > 0) (he : e ≤ 1) :
    (a%J+d+e)/J = d/J ∨ (a%J+d+e)/J = d/J+1 := by
  have h : a%J+d+e = a%J+d%J+e + J*(d/J) := by
    have := Nat.div_add_mod d J
    omega
  rw [h, Nat.add_mul_div_left _ _ hp]
  have hu : (a%J+d%J+e)/J < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by
    have := Nat.mod_lt a hp
    have := Nat.mod_lt d hp
    omega)
  have := Nat.zero_le ((a%J+d%J+e)/J)
  omega

theorem dot_lowTerm (a b x y t : ℕ) (hJ : J = 2^ℓ) (hd : d < 16*J) (he : e ≤ 1) :
    dot (lowTerm J (a%J) (x%J) d e)
      (high (a/J+t) (b/J+t) (x/J) (y/J) (pattern (x/J)) (pattern (y/J))) =
    (covers (a+J*t+d+e) x && covers (b/J+t+d/J) (y/J)) := by
  have hp : J > 0 := hJ ▸ Nat.two_pow_pos _
  have hi := (Nat.div_lt_iff_lt_mul hp).mpr hd
  rw [Nat.add_assoc (a+J*t), split_add a x t (d+e) hJ, ← Nat.add_assoc (a%J), lowTerm]
  dsimp only
  split
  · rename_i h
    rw [h, Bool.and_true]
    rcases quotient (d := d) a hp he with hq|hq
    · rw [ite_eq_left hq, dot_basis (by omega), hq]
      exact high_test _ _ _ _ hi false
    · rw [ite_eq_right (by omega : (a%J+d+e)/J ≠ d/J), dot_basis (by omega),
        hq, ← Nat.add_assoc _ (d/J)]
      exact high_test _ _ _ _ hi true
  · rename_i h
    simp [h, dot_zero]

theorem dot_low (a b x y t : ℕ) (hJ : J = 2^ℓ) (hb : J ∣ b) (hd : d < 16*J) :
    dot (low J (a%J) (x%J) (y%J) d)
      (high (a/J+t) (b/J+t) (x/J) (y/J) (pattern (x/J)) (pattern (y/J))) =
    test a b x y (J*t+d) := by
  rw [test, ← Nat.add_assoc, ← Nat.add_assoc, split_add b y t d hJ,
    Nat.mod_eq_zero_of_dvd hb, Nat.zero_add, low]
  split
  · rename_i h
    rw [h, Bool.and_true, dot_xor, dot_lowTerm a b x y t hJ hd (by decide : 0 ≤ 1),
      dot_lowTerm a b x y t hJ hd (by decide : 1 ≤ 1), Nat.add_zero]
    cases covers (b/J+t+d/J) (y/J) <;> simp
  · rename_i h
    simp [h, dot_zero]

end UTMs.Binary14.Access

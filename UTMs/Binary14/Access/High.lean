module

public import UTMs.Binary14.Access.Masks

/-!
# High bits of an address

A tile spans at most 13 positions. A group of J tiles can displace
the high address by 0 to 12, plus a possible carry. Compute all the
corresponding inclusion tests with two shifts of a 16-bit pattern.
-/

@[expose] public section

namespace UTMs.Binary14.Access

def pattern (x : ℕ) :=
  bits 16 (fun j => if covers j (x%16) then basis j else 0)

theorem pattern_test (x : ℕ) {i : ℕ} (hi : i < 16) :
    (pattern x).testBit i = covers i (x%16) := by
  rw [pattern, bits_test, ← parity_single hi (fun j => covers j (x%16))]
  apply parity.congr
  intro j hj
  by_cases h : i = j
  · subst j; split <;> simp_all [basis_test]
  · split <;> simp [h, Ne.symm h, basis_test]

theorem covers_div (a x : ℕ) {d J : ℕ} (h : J = 2^d) :
    covers a x = (covers (a/J) (x/J) && covers (a%J) (x%J)) := by
  have hp : J > 0 := h ▸ Nat.two_pow_pos _
  have he := covers_split (d := d) (i := x%J) (j := a%J)
    (by rw [← h]; exact Nat.mod_lt _ hp) (by rw [← h]; exact Nat.mod_lt _ hp) (a/J) (x/J)
  rwa [← h, Nat.div_add_mod, Nat.div_add_mod] at he

@[inline] def matches16 (a x p : ℕ) :=
  let v := a / 16
  let m := x / 16
  let u := if covers v m then p else 0
  let w := if covers (v+1) m then p else 0
  (u%2^16 ||| (w <<< 16)) >>> (a%16)

theorem matches_test (a x : ℕ) {i : ℕ} (hi : i ≤ 16) :
    (matches16 a x (pattern x)).testBit i = covers (a+i) x := by
  simp only [matches16, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft]
  rw [covers_div (a+i) x (show 16 = 2^4 by rfl)]
  by_cases h : a%16+i < 16
  · rw [show (a+i)/16 = a/16 by omega, show (a+i)%16 = a%16+i by omega]
    simp only [h, decide_true, Bool.true_and, show ¬a%16+i ≥ 16 by omega, decide_false,
      Bool.false_and, Bool.or_false]
    split <;> simp_all [pattern_test]
  · have hb : a%16+i-16 < 16 := by omega
    rw [show (a+i)/16 = a/16+1 by omega, show (a+i)%16 = a%16+i-16 by omega]
    simp only [h, decide_false, Bool.false_and, show a%16+i ≥ 16 by omega, decide_true,
      Bool.true_and, Bool.false_or]
    split <;> simp_all [pattern_test]

@[inline] def high (a b x y xp yp : ℕ) :=
  let u := matches16 a x xp
  let v := matches16 b y yp
  ((u &&& v) % 2^16) ||| (((u >>> 1) &&& v) <<< 16)

theorem high_test (a b x y : ℕ) {i : ℕ} (hi : i < 16) (carry : Bool) :
    (high a b x y (pattern x) (pattern y)).testBit (i+16*carry.toNat) =
      (covers (a+i+carry.toNat) x && covers (b+i) y) := by
  cases carry
  · simp only [high, Bool.toNat_false, Nat.mul_zero, Nat.add_zero, Nat.testBit_or,
      Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and, hi, decide_true,
      show ¬i ≥ 16 by omega, decide_false, Bool.false_and, Bool.true_and, Bool.or_false,
      matches_test a x hi.le, matches_test b y hi.le]
  · simp only [high, Bool.toNat_true, Nat.mul_one, Nat.testBit_or, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight,
      show ¬i+16 < 16 by omega, show i+16 ≥ 16 by omega, decide_false, decide_true,
      Bool.false_and, Bool.true_and, Bool.false_or, Nat.add_sub_cancel]
    rw [matches_test _ _ (by omega : 1+i ≤ 16), matches_test b y hi.le,
      show a+(1+i) = a+i+1 by omega]

end UTMs.Binary14.Access

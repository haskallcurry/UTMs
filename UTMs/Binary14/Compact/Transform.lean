module

public import UTMs.Binary14.Compact.Mask

/-!
# A verified bit-parallel program encoder

After the XOR transform, set the even bit of each pair. The resulting
integer has exactly the cells of the prefix-XOR memory in tape order.
-/

@[expose] public section

namespace UTMs.Binary14.Compact.Buffer

open List Grill13

theorem HoldsAt.append {x a : ℕ} {u v : Bits}
    (hu : HoldsAt x a u) (hv : HoldsAt x (a+2*u.length) v) :
    HoldsAt x a (u ++ v) := by
  intro i hi
  rw [length_append] at hi
  by_cases h : i < u.length
  · rw [getElem?_append_left h]; exact hu _ h
  · rw [getElem?_append_right (by omega), hv _ (by omega),
      show a + 2*u.length + (2*(i-u.length)+1) = a + (2*i+1) by omega]

theorem transform_correct {d x j b : ℕ} {w : Bits} (hw : w.length = 2^d)
    (hj : j < 2^b) (hx : HoldsAt x (j*(2*2^d)) w) :
    HoldsAt (transform d b x) (j*(2*2^d)) (encode d w) := by
  induction d generalizing x j b w with
  | zero => exact hx
  | succ d ih =>
    have hp : (w.take (2^d)).length = 2^d := by
      rw [length_take, hw, Nat.pow_succ]; omega
    have hs : (w.drop (2^d)).length = 2^d := by
      rw [length_drop, hw, Nat.pow_succ]; omega
    have hm : (zipWith (· ^^ ·) (w.take (2^d)) (w.drop (2^d))).length = 2^d := by
      rw [length_zipWith, hp, hs, Nat.min_self]
    have hl := ih hm (show 2*j < 2^(b+1) by rw [Nat.pow_succ]; omega) (lower_half hx hj hw)
    have hr := ih hs (show 2*j+1 < 2^(b+1) by rw [Nat.pow_succ]; omega) (upper_half hx hj hw)
    rw [encode, transform, show j*(2*2^(d+1)) = (2*j)*(2*2^d) by rw [Nat.pow_succ]; ac_rfl]
    apply hl.append
    rw [packed_length hm]
    rwa [Nat.succ_mul (2*j)] at hr

theorem pairs_length (w : Bits) : (pairs w).length = 2*w.length :=
  Counter.uniform_length (f := fun b => [true,b]) (fun _ => rfl) _

theorem pairs_at {w : Bits} {i : ℕ} (hi : i < w.length) :
    (pairs w)[2*i]? = some true ∧ (pairs w)[2*i+1]? = w[i]? := by
  induction w generalizing i with
  | nil => cases hi
  | cons a w ih =>
    cases i with
    | zero => exact ⟨rfl,rfl⟩
    | succ i =>
      rw [Nat.mul_succ]
      exact ih (by simpa using hi)

/-- Insert all the guard ones after transforming the data bits. -/
def encodePairs (d : ℕ) (x : Buffer) : Buffer :=
  mk x.size (transform d 0 x.bits ||| mask 1 d)

theorem Holds.encodePairs {d : ℕ} {x : Buffer} {w : Bits} (h : x.Holds (pairs w))
    (hw : w.length = 2^d) :
    (x.encodePairs d).Holds (pairs (encode d w)) := by
  have he := packed_length hw
  have hx : HoldsAt x.bits (0*(2*2^d)) w := by
    intro i hi
    rw [Nat.zero_mul, Nat.zero_add, h.atBit, (pairs_at hi).2, getElem?_eq_getElem hi]; rfl
  have ht := transform_correct hw (show 0 < 2^0 by decide) hx
  have hl := h.size
  rw [pairs_length, hw] at hl
  constructor
  · rw [Buffer.encodePairs, pairs_length, he]; exact hl
  · intro j
    rw [Buffer.encodePairs, Nat.testBit_or]
    by_cases hj : j < 2*2^d
    · have hq : j/2 < (encode d w).length := by omega
      obtain ⟨hi, hv⟩ := pairs_at hq
      have hh := ht (j/2) hq
      rw [Nat.zero_mul, Nat.zero_add] at hh
      by_cases h₀ : j%2 = 0
      · rw [show j = 2*(j/2) by omega, hi,
          show 2*(j/2) = j/2*(2*1)+0 by omega, mask_at (by omega) (by decide), decide_eq_true (by decide : 0 < 1), Bool.or_true]
        rfl
      · rw [show j = 2*(j/2)+1 by omega, hv, hh,
          show 2*(j/2)+1 = j/2*(2*1)+1 by omega, mask_at (by omega) (by decide), decide_eq_false (by decide : ¬1 < 1), Bool.or_false]
        rfl
    · have hn := ((ones_ok 1).app (zeros_ok 1)).copiesOf (2^d)
      rw [mask, hn.atBit, getElem?_eq_none
        (by rw [length_copies, length_append, length_replicate, length_replicate]; omega),
        getElem?_eq_none (by rw [pairs_length]; omega)]
      have hz : ∀ i ≥ j, x.bits.testBit i = false := by
        intro i hi
        rw [h.atBit, getElem?_eq_none (by rw [pairs_length]; omega)]
        rfl
      rw [preserve_blank _ _ hz]; rfl

end UTMs.Binary14.Compact.Buffer

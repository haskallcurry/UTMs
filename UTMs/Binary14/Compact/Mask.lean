module

public import UTMs.Binary14.Compact.Buffer

/-!
# Parallel XOR of adjacent half blocks

A single shift, mask and XOR updates every pair of halves of a given
width. This is the outer step of the divide-and-conquer program encoder,
performed in parallel on a packed natural number.
-/

@[expose] public section

namespace UTMs.Binary14.Compact.Buffer

open List

theorem copies_at {n j i : ℕ} {u : Bits} (hj : j < n) (hi : i < u.length) :
    (copies n u)[j*u.length+i]? = u[i]? := by
  rw [show n = j + ((n-j-1)+1) by omega, copies_add, copies_succ,
    getElem?_append_right (by rw [length_copies]; omega), length_copies,
    Nat.add_sub_cancel_left, getElem?_append_left hi]

/-- At each level, retain just the first half of each block. -/
def mask (w b : ℕ) := ((ones w ++ zeros w).copiesOf (2^b)).bits

theorem mask_at {w b j i : ℕ} (hj : j < 2^b) (hi : i < 2*w) :
    (mask w b).testBit (j*(2*w)+i) = decide (i < w) := by
  have hh := ((ones_ok w).app (zeros_ok w)).copiesOf (2^b)
  have he : (replicate w true ++ replicate w false).length = 2*w := by simp; omega
  rw [mask, hh.atBit, ← he, copies_at hj (by omega)]
  by_cases h : i < w
  · rw [getElem?_append_left (by rw [length_replicate]; omega), getElem?_replicate,
      ite_eq_left h, decide_eq_true h]
    rfl
  · rw [getElem?_append_right (by rw [length_replicate]; omega), getElem?_replicate,
      ite_eq_left (by rw [length_replicate]; omega), decide_eq_false h]
    rfl

def layer (w b x : ℕ) := x ^^^ ((x >>> w) &&& mask w b)

theorem layer_low {w b j i : ℕ} (x : ℕ) (hj : j < 2^b) (hi : i < w) :
    (layer w b x).testBit (j*(2*w)+i) =
      (x.testBit (j*(2*w)+i) ^^ x.testBit (j*(2*w)+w+i)) := by
  rw [layer, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
    mask_at hj (by omega), decide_eq_true hi, Bool.and_true,
    show w+(j*(2*w)+i) = j*(2*w)+w+i by omega]

theorem layer_high {w b j i : ℕ} (x : ℕ) (hj : j < 2^b) (hi : i < w) :
    (layer w b x).testBit (j*(2*w)+w+i) = x.testBit (j*(2*w)+w+i) := by
  rw [Nat.add_assoc, layer, Nat.testBit_xor, Nat.testBit_and,
    mask_at hj (by omega), decide_eq_false (by omega), Bool.and_false, Bool.xor_false]

def transform : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | d+1, b, x => transform d (b+1) (layer (2*2^d) b x)

theorem preserve_blank {x i : ℕ} (d b : ℕ) (h : ∀ j ≥ i, Nat.testBit x j = false) :
    (transform d b x).testBit i = false := by
  induction d generalizing b x with
  | zero => exact h i le_rfl
  | succ d ih =>
    rw [transform]
    apply ih
    intro j hj
    rw [layer, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftRight,
      h j hj, h _ (by omega), Bool.false_and, Bool.xor_false]

/-- Only the odd members of the program pairs store data. -/
def HoldsAt (x offset : ℕ) (w : Bits) : Prop :=
  ∀ i, i < w.length → w[i]? = some (x.testBit (offset + (2*i+1)))

theorem lower_half {x j d b : ℕ} {w : Bits}
    (hx : HoldsAt x (j*(2*2^(d+1))) w) (hj : j < 2^b) (hw : w.length = 2^(d+1)) :
    HoldsAt (layer (2*2^d) b x) ((2*j)*(2*2^d))
      (zipWith (· ^^ ·) (w.take (2^d)) (w.drop (2^d))) := by
  intro i hi
  rw [Nat.pow_succ] at hw hx
  rw [length_zipWith, length_take, length_drop] at hi
  have he : (2*j)*(2*2^d) = j*(2*(2*2^d)) := by ac_rfl
  rw [getElem?_zipWith, getElem?_take, ite_eq_left (by omega), getElem?_drop,
    hx i (by omega), hx _ (by omega), he, layer_low x hj (by omega)]
  rw [show 2^d*2 = 2*2^d by omega, show 2*(2^d+i)+1 = 2*2^d+(2*i+1) by omega,
    Nat.add_assoc _ (2*2^d) (2*i+1)]

theorem upper_half {x j d b : ℕ} {w : Bits}
    (hx : HoldsAt x (j*(2*2^(d+1))) w) (hj : j < 2^b) (hw : w.length = 2^(d+1)) :
    HoldsAt (layer (2*2^d) b x) ((2*j+1)*(2*2^d)) (w.drop (2^d)) := by
  intro i hi
  rw [Nat.pow_succ, Nat.mul_comm (2^d) 2] at hw hx
  rw [length_drop] at hi
  have he : (2*j)*(2*2^d) = j*(2*(2*2^d)) := by ac_rfl
  rw [getElem?_drop, hx _ (by omega), Nat.add_mul, Nat.one_mul, he, layer_high x hj (by omega),
    show 2*(2^d+i)+1 = 2*2^d+(2*i+1) by omega, ← Nat.add_assoc]

end UTMs.Binary14.Compact.Buffer

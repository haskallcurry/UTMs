module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Nat.Log

/-!
# The cyclic program encoder

Read the desired output word backwards and periodically. At the rightmost
program cell store its current bit, then, moving left, the first differences,
second differences, and so on, all over the two-element field. The next
difference after the leftmost cell vanishes by the power-of-two identity.
Thus a prefix XOR advances the desired word by one output.

The executable encoder below uses the equivalent divide-and-conquer algorithm.
The proof via differences never needs to materialize a matrix.
-/

@[expose] public section

namespace UTMs.Grill13

open List Function

/-- Extending a scan by one cell XORs the old cell with the preceding output.
The final parameter is the bit delivered to the queue controller. -/
inductive Scan : List Bool → List Bool → Bool → Prop
  | nil : Scan [] [] false
  | snoc {u v b} (h : Scan u v b) (c : Bool) :
      Scan (u ++ [b ^^ c]) (v ++ [c]) c

/-- Encode `2^d` desired bits by recursively encoding the XOR of the two
halves and then the second half. -/
def encode : ℕ → List Bool → List Bool
  | 0, w => w
  | d+1, w =>
    let h := 2^d
    let u := w.take h
    let v := w.drop h
    encode d (zipWith (· ^^ ·) u v) ++ encode d v

namespace Encoder

abbrev Stream := ℕ → Bool

def shift (f : Stream) : Stream := fun i => f (i+1)

def diff (f : Stream) : Stream := fun i => f i ^^ f (i+1)

theorem shift_diff (f : Stream) : shift (diff f) = diff (shift f) := rfl

theorem diff_pow (d : ℕ) (f : Stream) (i : ℕ) :
    diff^[2^d] f i = (f i ^^ f (i + 2^d)) := by
  induction d generalizing f i with
  | zero => rfl
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_two, iterate_add_apply, ih, ih, ih, Nat.add_assoc,
      ← Bool.xor_assoc, Bool.xor_assoc (f i), Bool.xor_self, Bool.xor_false]

/-- The state of the program at a given instant, ordered left to right. -/
def row : ℕ → Stream → List Bool
  | 0, _ => []
  | n+1, f => row n (diff f) ++ [f 0]

theorem row_add (n m : ℕ) (f : Stream) :
    row (n+m) f = row n (diff^[m] f) ++ row m f := by
  induction m generalizing f with
  | zero => simp [row]
  | succ m ih => rw [Nat.add_succ, row, ih, iterate_succ_apply, row, append_assoc]

theorem scan_row (n : ℕ) (f : Stream) (h : diff^[n] f 0 = false) :
    Scan (row n (shift f)) (row n f) (f 0) := by
  induction n generalizing f with
  | zero =>
    change f 0 = false at h
    rw [h]
    exact .nil
  | succ n ih =>
    rw [row, row, ← shift_diff f]
    have hs := (ih (diff f) h).snoc (f 0)
    have he : (diff f 0 ^^ f 0) = shift f 0 := by
      simp only [diff, shift]
      cases f 0 <;> cases f 1 <;> rfl
    rwa [he] at hs

/-- It suffices to know the first `2^d` entries of the backwards stream. -/
theorem encode_eq (d : ℕ) (w : List Bool) (f : Stream) (hw : w.length = 2^d)
    (hf : ∀ i, i < w.length → w.reverse[i]? = some (f i)) :
    encode d w = row (2^d) f := by
  induction d generalizing w f with
  | zero =>
    obtain ⟨b, rfl⟩ := length_eq_one_iff.mp hw
    have := hf 0 (by simp)
    simpa [encode, row] using this
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_two] at hw ⊢
    rw [encode, row_add]
    have h₁ : (w.take (2^d)).length = 2^d := by simp [hw]
    have h₂ : (w.drop (2^d)).length = 2^d := by simp [hw]
    have hv (i : ℕ) (hi : i < 2^d) :
        (w.drop (2^d)).reverse[i]? = some (f i) := by
      rw [reverse_drop, getElem?_take_of_lt, hf] <;> omega
    dsimp only
    congr 1
    · apply ih
      · simp [h₁, h₂]
      intro i hi
      simp only [length_zipWith, h₁, h₂, min_self] at hi
      rw [reverse_zipWith (h₁.trans h₂.symm), getElem?_zipWith, hv _ hi, reverse_take,
        getElem?_drop, hf, diff_pow, hw, Nat.add_sub_cancel, Nat.add_comm i]
      · simp [Bool.xor_comm]
      · omega
    · apply ih _ _ h₂
      simpa only [h₂] using hv

def periodic (w : List Bool) : Stream := fun i => w[i % w.length]?.getD false

theorem encode_periodic (d : ℕ) (w : List Bool) (hw : w.length = 2^d) :
    encode d w = row (2^d) (periodic w.reverse) := by
  apply encode_eq d w _ hw
  intro i hi
  simp [periodic, Nat.mod_eq_of_lt hi, getElem?_eq_getElem (l := w.reverse) (i := i)
    (by simpa using hi)]

theorem periodic_rotate (w : List Bool) (hw : 0 < w.length) :
    periodic (w.rotate 1) = shift (periodic w) := by
  funext i
  simp only [periodic, shift, length_rotate, getElem?_rotate (Nat.mod_lt i hw),
    Nat.mod_add_mod]

end Encoder

open Encoder

/-- A scan emits the first requested bit and rotates the requested word. -/
theorem scan_encode (d : ℕ) (b : Bool) (bs : List Bool) (hw : bs.length + 1 = 2^d) :
    Scan (encode d (b :: bs)) (encode d (bs ++ [b])) b := by
  rw [encode_periodic d (b :: bs) hw, encode_periodic d (bs ++ [b]) (by simpa using hw), reverse_cons,
    reverse_append, reverse_singleton, singleton_append]
  let w := b :: bs.reverse
  have hn : w.length = 2^d := by simp [w, hw]
  have hr : w.rotate 1 = bs.reverse ++ [b] := by simp [w]
  rw [← hr, periodic_rotate w (by simp [w])]
  have hd : diff^[2^d] (periodic w) 0 = false := by
    rw [diff_pow]
    simp [periodic, hn]
  exact scan_row _ (periodic w) hd

end UTMs.Grill13

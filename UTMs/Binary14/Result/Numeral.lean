module

public import UTMs.Binary14.Result.Digits

/-!
# Decoding one numeral on the main track
-/

@[expose] public section

namespace UTMs.Binary14.Result.Stack

open Turing PartrecToTM2 BinaryWords List

theorem cell_main (a : Γ') : (cell a).2 K'.main = some a := by
  simp [cell]

theorem cell_injective : Function.Injective cell := by
  intro a b h
  have he := congrArg (fun x : Symbol => x.2 K'.main) h
  simpa only [cell_main, Option.some.injEq] using he

theorem cell_nonblank (a : Γ') : cell a ≠ default := by
  intro h
  have hh := cell_main a
  rw [h] at hh
  cases hh

theorem bottom_nonblank : bottom ≠ default := by
  intro h
  cases congrArg Prod.fst h

theorem bottom_ne (a : Γ') : bottom ≠ cell a := by
  intro h
  cases congrArg Prod.fst h

variable {k : ℕ} (enc : Symbol → List.Vector Bool k)

def low := digit enc (cell Γ'.bit0)
def high := digit enc (cell Γ'.bit1)
def numeral := unpack k (low enc) (high enc)

theorem numeral_primrec : Primrec (numeral enc) := unpack_primrec _ _ _

variable (hi : Function.Injective enc)

include hi

theorem bit_ne : high enc ≠ low enc := by
  intro h
  cases cell_injective (digit_inj enc hi h)

theorem read_bits (n : ℕ) :
    foldBits enc (low enc) (high enc) ((trNat n).reverse.map cell) 0 = n := by
  by_cases hn : n = 0
  · subst n; rw [trNat_zero]; rfl
  have ih := read_bits (n/2)
  unfold foldBits at ih
  rw [Binary.Realizable.trNat_pos n hn, reverse_cons, map_append, map_singleton,
    foldBits, foldl_append, ih, foldl_cons, foldl_nil]
  by_cases hb : n % 2 = 0
  · rw [ite_eq_left hb]
    change addBit (low enc) (high enc) _ (low enc) = _
    rw [addBit, ite_eq_left rfl]; omega
  · rw [ite_eq_right hb]
    change addBit (low enc) (high enc) _ (high enc) = _
    rw [addBit, ite_eq_right (bit_ne enc hi), ite_eq_left rfl]; omega
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

variable (h₀ : enc default = List.Vector.replicate k false)
include h₀

theorem positive_digit {s : Symbol} (h : s ≠ default) : 0 < digit enc s := by
  have hz : digit enc default = 0 := by
    rw [digit, h₀]
    exact number_zeros k
  exact Nat.pos_of_ne_zero (fun he => h (digit_inj enc hi (he.trans hz.symm)))

theorem numeral_correct (n : ℕ) : numeral enc (packed enc (word n)) = n := by
  have hp : ∀ s ∈ word n, 0 < digit enc s := by
    intro s hs
    apply positive_digit enc hi h₀
    rw [word_eq, mem_cons] at hs
    rcases hs with rfl | hs
    · exact bottom_nonblank
    · obtain ⟨a, _, rfl⟩ := mem_map.mp hs
      exact cell_nonblank a
  have hb (a : Γ') : digit enc bottom ≠ digit enc (cell a) :=
    fun h => bottom_ne a (digit_inj enc hi h)
  have he : addBit (low enc) (high enc) 0 (digit enc bottom) = 0 := by
    rw [low, high, addBit, ite_eq_right (hb _), ite_eq_right (hb _)]
  rw [numeral, unpack_eq enc (code0 := low enc) (code1 := high enc) (positive_digit enc hi h₀ (cell_nonblank .bit0))
    (positive_digit enc hi h₀ (cell_nonblank .bit1)) _ hp, word_eq, foldBits, foldl_cons, he]
  exact read_bits enc hi n

end UTMs.Binary14.Result.Stack

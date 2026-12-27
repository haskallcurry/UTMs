module

public import UTMs.Binary14.Fixed.Left

/-!
# Translating a word to a copy count and a reflected number to a gap

The low two bits of a reflected output are the scanned bit and the
nearest bit on the left. Discard both. Adding one to the remaining
number produces a trailing zero for each consecutive low one.
-/

@[expose] public section

namespace UTMs.Binary14.Fixed

open List Result
open Binary (number)

theorem low_ones (xs : List Bool) :
    ∃ m : ℕ, m % 2 = 1 ∧ number xs + 1 = m * 2^(xs.takeWhile id).length := by
  induction xs with
  | nil => exact ⟨1, rfl, rfl⟩
  | cons b xs ih =>
    cases b with
    | false =>
      rw [takeWhile_cons_of_neg (by decide), length_nil, Nat.pow_zero, number, Bool.toNat_false]
      exact ⟨_, by omega, (Nat.mul_one _).symm⟩
    | true =>
      obtain ⟨m, hm, he⟩ := ih
      refine ⟨m, hm, ?_⟩
      rw [takeWhile_cons_of_pos rfl, length_cons, Nat.pow_succ, ← Nat.mul_assoc,
        ← he, number, Bool.toNat_true]
      omega

def ones (n : ℕ) := ((n+1) / oddPart (n+1)).log2

theorem ones_number (xs : List Bool) : ones (number xs) = (xs.takeWhile id).length := by
  obtain ⟨m, hm, he⟩ := low_ones xs
  rw [ones, he, oddPart_scale _ _ hm, Nat.mul_div_cancel_left _ (show 0 < m by omega),
    Nat.log2_two_pow]

def extract (n : ℕ) := ones (n/4)

theorem extract_eq {Q : Type} (c : Binary.Config Q) :
    extract (answer (reflect c)) = gap c.tape := by
  have he : answer (reflect c) / 4 = number c.tape.left.tail := by
    change number (c.tape.read :: c.tape.left) / 4 = _
    have := Bool.toNat_le c.tape.read
    cases c.tape.left with
    | nil => simp only [number, tail_nil]; omega
    | cons b bs =>
      have := Bool.toNat_le b
      rw [number, number, tail_cons]
      omega
  rw [extract, he, ones_number]
  rfl

open Primrec in
theorem extract_primrec : Primrec extract := by
  have hs : Primrec fun n => n / 4 + 1 := nat_add.comp (nat_div.comp .id (const 4)) (const 1)
  exact log_two.comp (nat_div.comp hs (oddPart_primrec.comp hs))

theorem stack_size (xs : List Bool) (a : ℕ) :
    number (replicate a true ++ false :: xs) + 1 = 2^a * (2 * number xs + 1) := by
  have h (n : ℕ) : number (replicate n true) + 1 = 2^n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [replicate_succ, number, Bool.toNat_true, Nat.pow_succ]
      omega
  rw [number_append, length_replicate, number, Bool.toNat_false,
    Nat.add_zero (2 * number xs), Nat.mul_add, Nat.mul_one]
  have := h a
  omega

theorem count_eq (xs : List Bool) :
    Repeat.count xs + 1 = 2^(xs.length + 3) * (2 * number xs + 1) :=
  stack_size _ _

end UTMs.Binary14.Fixed

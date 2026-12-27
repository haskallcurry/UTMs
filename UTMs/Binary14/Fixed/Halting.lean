module

public import UTMs.Binary14.Fixed.Universal

/-!
# What every copy count does

Write k+1 as 2^a (2n+1). The source skips the first a ones and the first
zero. Halting is then exactly halting of the original machine on the
little-endian binary expansion of n. No size hypothesis is required.
-/

@[expose] public section

namespace UTMs.Binary14.Fixed

open StateTransition State Result List
open Binary (number)

def bits := Nat.binaryRec (motive := fun _ => List Bool) [] (fun b _ bs => b :: bs)

theorem number_bits (n : ℕ) : number (bits n) = n := by
  induction n using Nat.binaryRec' with
  | zero => rw [bits, Nat.binaryRec_zero]; rfl
  | bit b n h ih =>
    rw [bits, Nat.binaryRec_eq b n (.inr h), number, ← bits, ih, Nat.bit_val]

theorem blank_left {α : Type} [DecidableEq α] (T : Binary.Machine α) (q : α) (n : ℕ)
    (xs : List Bool) :
    Halts T.step ⟨q, Tape.atRight false (replicate n false) xs⟩ ↔
      Halts T.step (Binary.input q xs) := by
  have he : Binary.middle (⟨q, Tape.atRight false (replicate n false) xs⟩ : Binary.Config α) =
      Binary.middle (Binary.input q xs) := by
    simp only [Binary.middle, Binary.cells, Binary.input, Tape.atRight, number_zeros, number]
  rw [← Repeat.halts_iff T, ← Repeat.halts_iff T (Binary.input q xs)]
  simp only [Repeat.word, Repeat.entries, he]
  rfl

theorem halts_factor (xs : List Bool) (a k : ℕ)
    (hk : k+1 = 2^a * (2 * number xs + 1)) :
    Halts machine.step (Binary.input L (input k)) ↔ Halts machine.step (Binary.input L xs) := by
  have he : k = number (replicate a true ++ false :: xs) :=
    Nat.succ.inj (hk.trans (stack_size xs a).symm)
  rw [he, ← load_word, Repeat.halts_iff]
  let c : Binary.Config Q :=
    ⟨none, Tape.atRight false [] (replicate (a+1) true ++ false :: xs)⟩
  have hc : load (replicate a true ++ false :: xs) = reflect c := by
    dsimp only [c]
    rw [replicate_succ]; rfl
  rw [hc, source, Halts, reflect_eval]
  change Halts (Repeat.strip machine L).step c ↔ _
  have hs := reaches_of_runFor (Repeat.clear machine L xs (a+1) 0)
  rw [replicate_zero] at hs
  rw [Halts, reaches_eval hs]
  exact (Repeat.embed_halts machine L _).trans (blank_left machine L _ xs)

/-- For halting alone, use twice the numerical value of the word. -/
theorem even (xs : List Bool) :
    Halts machine.step (Binary.input L (input (2 * number xs))) ↔
      Halts machine.step (Binary.input L xs) :=
  halts_factor xs 0 _ (by rw [Nat.pow_zero, Nat.one_mul])

def inner (k : ℕ) := bits (oddPart (k+1) / 2)

theorem factor (k : ℕ) : k+1 = 2^(ones k) * (2 * number (inner k) + 1) := by
  obtain ⟨m, hm, he⟩ := low_ones (bits k)
  rw [← ones_number, number_bits] at he
  have ho : oddPart (k+1) = m := by rw [he, oddPart_scale _ _ hm]
  rw [inner, ho, number_bits, show 2 * (m/2) + 1 = m by omega, Nat.mul_comm]
  exact he

theorem all_counts (k : ℕ) :
    Halts machine.step (Binary.input L (input k)) ↔
      Halts machine.step (Binary.input L (inner k)) :=
  halts_factor _ _ _ (factor k)

theorem same_halting (k : ℕ) :
    Halts machine.step (Binary.input L (input (2*k+1))) ↔
      Halts machine.step (Binary.input L (input k)) := by
  apply Iff.trans (halts_factor (inner k) (ones k + 1) _ ?_) (all_counts k).symm
  rw [Nat.pow_succ, Nat.mul_comm (2^ones k), Nat.mul_assoc, ← factor]
  omega

end UTMs.Binary14.Fixed

module

public import UTMs.Binary14.Fixed.Halting

/-!
# Exact output length for the fixed family

This formula applies even for copy counts without the long preamble
needed for the numerical readout.
-/

@[expose] public section

namespace UTMs.Binary14.Fixed

open StateTransition State Result

theorem row_size (xs : List Bool) :
    (Repeat.entries (load xs)).length = Binary.number xs + 2 := by
  simp [load, Repeat.entries, Binary.middle, Binary.cells, Binary.number]

def finalGap (k t y : ℕ) :=
  let m := 1712*(k+2)*2^(3*t) + y - 496*(k+2)
  (18*m + 17)*2^101 + 3

theorem output_length {xs : List Bool} {t : ℕ} {d : Binary.Config Q}
    (hr : runFor source.step t (load xs) = some d) (hs : source.step d = none) :
    ∃ z ∈ eval machine.step (Binary.input L (input (Binary.number xs))),
      gap z.tape = finalGap (Binary.number xs) t (answer d) := by
  obtain ⟨k, hk, he⟩ := Repeat.packet_count (Repeat.ready (load xs)) hr hs
  rw [row_size] at he
  have h := Encoding.timed (target source) 0 (state (load xs).tape.read (Repeat.entries (load xs)))
    (Expansion.phase_lt (load xs).tape.read)
  obtain ⟨u, hu, hw⟩ := h.advance_many hk
  obtain ⟨z, hz, hg⟩ := hu.end_gap
  rw [← load_word, Repeat.word, Encoding.left_start, reaches_eval hw]
  refine ⟨z, hz, ?_⟩
  rw [hg, scale, Nat.zero_add, finalGap, ← he, Nat.add_sub_cancel]

theorem output_length_variant {r : State} (h : r = C ∨ r = L ∨ r = M)
    {xs : List Bool} {t : ℕ} {d : Binary.Config Q}
    (hr : runFor source.step t (load xs) = some d) (hs : source.step d = none) :
    ∃ z ∈ eval (variant r).step (Binary.input L (input (Binary.number xs))),
      gap z.tape = finalGap (Binary.number xs) t (answer d) := by
  apply (Part.mem_map_iff (fun z : Config => gap z.tape)).mp
  rw [Binary.input, Variant.same_result h _ gap]
  exact (Part.mem_map_iff _).mpr (output_length hr hs)

end UTMs.Binary14.Fixed

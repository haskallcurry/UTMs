module

public import UTMs.Binary14.Result.Universal

/-!
# A source that computes 2n+1

Preserve the input, write a one immediately to its left, and stop with
the head on that one. The proof calculates the source run, then uses
the simulation theorem without constructing the large physical input.
-/

@[expose] public section

namespace UTMs.Binary14.Result.Example

open StateTransition

def prepend : Binary.Machine (Fin 4) where
  states := List.finRange 4
  covers := List.mem_finRange
  table
    | 0, b => some ⟨b, .left, 1⟩
    | 1, _ => some ⟨true, .left, 2⟩
    | 2, b => some ⟨b, .right, 3⟩
    | 3, _ => none

theorem prepend_result (bs : List Bool) :
    2*Binary.number bs + 1 ∈
      (eval prepend.step (Binary.input 0 bs)).map answer := by
  apply (Part.mem_map_iff _).mpr
  cases bs with
  | nil => exact ⟨⟨3, [false], true, [false]⟩, mem_eval.mpr
      ⟨.head rfl (.head rfl (.single rfl)), rfl⟩, rfl⟩
  | cons b bs => exact ⟨⟨3, [false], true, b :: bs⟩, mem_eval.mpr
      ⟨.head rfl (.head rfl (.single rfl)), rfl⟩, rfl⟩

theorem twice_plus_one (bs : List Bool) :
    ∃ t ∈ eval machine.step (Binary.input .L (inputWord prepend (Binary.input 0 bs))),
      decode t.tape = 2*Binary.number bs + 1 := by
  apply (Part.mem_map_iff _).mp
  rw [universal]
  exact prepend_result bs

theorem thirteen :
    ∃ t ∈ eval machine.step
      (Binary.input .L (inputWord prepend (Binary.input 0 [false, true, true]))),
      decode t.tape = 13 := twice_plus_one [false, true, true]

end UTMs.Binary14.Result.Example

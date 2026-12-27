module

public import UTMs.Binary14.Result.Universal

/-!
# Size of the output-preserving input

The preloaded gap and the payload are both linear in the padded number
of source letters. The program and the scale are fixed for the source.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open List Counter

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

theorem target_letters_length :
    (target M).letters.length = 19 + 1448 * (2 + 20 * M.states.length) := by
  have ha : (Binary.alphabet M).length = 2 + 20 * M.states.length := by
    rw [Binary.alphabet, length_cons, length_cons, uniform_length (m := 20) (fun _ => rfl)]
    omega
  change (alphabet (Binary.grammar M)).length = _
  rw [alphabet, length_append, length_map, length_finRange, uniform_length (m := 1448)]
  · rw [← ha]; rfl
  · intro x
    rw [length_append, uniform_length (m := 36) (fun _ => by rw [length_map, length_finRange]),
      length_finRange]
    rfl

theorem program_cells :
    (pairs (Encoding.program (target M))).length = 2^(Words.depth (target M).costExp + 1) := by
  rw [pairs, uniform_length (m := 2) (fun _ => rfl), Encoding.program,
    packed_length (Words.program_size (target M).program_cost), Nat.pow_succ, Nat.mul_comm]

theorem one_state_program_cells (h : M.states.length = 1) :
    (pairs (Encoding.program (target M))).length = 2^91 := by
  rw [program_cells]
  have hr : (target M).rank = 15 := by rw [Table.rank, target_letters_length, h]; decide +kernel
  have hz : (target M).costExp = 44 := by
    rw [Table.costExp, Table.logJ, Table.samples, Table.r, hr]
    decide +kernel
  rw [hz]; rfl

omit [DecidableEq Q] in
theorem initial_short (c : Binary.Config Q) : Short (initial c) := by
  intro e he
  obtain ⟨_, _, rfl⟩ := mem_map.mp he
  rfl

theorem payload_length (c : Binary.Config Q) :
    (Encoding.payload (target M) (state c.tape.read (initial c))).length =
      (target M).cells * (18 * (initial c).length) +
      2^(target M).scale * Expansion.phase c.tape.read := by
  rw [Encoding.payload, data_length, state]
  dsimp only
  rw [length_append, uniform_length (fun x => ((target M).packet_ok x).1),
    row_length (initial_short _), length_replicate, Nat.mul_add, Table.cells, ← Table.scale_eq,
    Nat.mul_comm (Expansion.phase _)]
  simp only [Nat.mul_assoc]

/-- Every input includes a gap offset of 496 packets and 18 data packets
per initial letter. The extra fraction of a packet gives the phase. -/
theorem inputWord_length (c : Binary.Config Q) :
    (inputWord M c).length =
      2^(Words.depth (target M).costExp + 1) + 5 +
        (target M).cells * (514 * (initial c).length) +
        2^(target M).scale * Expansion.phase c.tape.read := by
  have h : 514 * (initial c).length = 496 * (initial c).length + 18 * (initial c).length := by
    omega
  simp only [inputWord, Encoding.word, queue, length_append, length_cons, length_nil,
    length_replicate, program_cells, payload_length, h, Nat.mul_add]
  omega

end UTMs.Binary14.Result

module

public import UTMs.Binary14.Input

/-!
# Size of the compiled input

The compiler uses very large constants. These formulas count the tape cells
without constructing any part of the program or running the machine.
-/

@[expose] public section

namespace UTMs.Binary14

open List Compiler Counter

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

/-- The alphabet includes unused combinations of stage and index. -/
theorem target_letters_length :
    (target M).letters.length = 2 + 36 * 36 * (2 + 20 * M.states.length) := by
  have ha : (Binary.alphabet M).length = 2 + 20 * M.states.length := by
    rw [Binary.alphabet, length_cons, length_cons, uniform_length (m := 20) (fun _ => rfl)]
    omega
  change (Expansion.alphabet (Binary.grammar M)).length = _
  rw [Expansion.alphabet, length_cons, length_cons, uniform_length (m := 36 * 36)]
  · change 36 * 36 * (Binary.alphabet M).length + 1 + 1 = _
    rw [ha]; omega
  · intro x
    rw [uniform_length (m := 36) (fun _ => by rw [length_map, length_finRange]),
      length_finRange]

/-- z, the base-two logarithm of the cost of the word program. -/
def exponent (states : ℕ) :=
  let rank := Nat.clog 2 (2 + 36 * 36 * (2 + 20 * states))
  8 + (4 + (rank + Nat.clog 2 (2 * 2^rank + 33 + 1)))

theorem exponent_eq : (target M).costExp = exponent M.states.length := by
  simp only [Table.costExp, Table.logJ, Table.samples, Table.r, Table.rank,
    target_letters_length, exponent]

theorem program_cells :
    (pairs (program M)).length = 2^(Words.depth (exponent M.states.length) + 1) := by
  rw [pairs, uniform_length (m := 2) (fun _ => rfl), program]
  dsimp only
  rw [packed_length (Words.program_size (target M).program_cost), exponent_eq, Nat.pow_succ,
    Nat.mul_comm]

/-- Even a one-state source needs 2^91 cells just for the program pairs. -/
theorem one_state_program_cells (h : M.states.length = 1) :
    (pairs (program M)).length = 2^91 := by
  rw [program_cells, h]
  have he : exponent 1 = 44 := by decide +kernel
  rw [he]; rfl

theorem data_length (n : ℕ) (xs : List Bool) :
    (Words.data n xs).length = (n*2) * xs.length := by
  rw [Words.data, uniform_length (m := n*2)]
  intro b
  rw [Words.block, length_copies]; rfl

theorem payload_length (c : Binary.Config Q) :
    (payload M c).length =
      Words.half (target M).costExp * 2 * ((target M).period * (packets M c).length) := by
  unfold payload
  rw [data_length, uniform_length (fun x => ((target M).packet_ok x).1)]

omit [DecidableEq Q] in
theorem packets_length (c : Binary.Config Q) :
    (packets M c).length = if M.fetch c = none then 0 else
      18 * (Binary.number c.tape.left + Binary.number c.tape.right + 2) := by
  unfold packets
  split
  · rfl
  · rw [uniform_length (fun x => Expansion.length_block x 18)]
    simp only [Binary.initial, Binary.cells, length_append, length_replicate, length_cons,
      length_nil]
    omega

/-- Count the delimiter, gap, marker and explicit trailing blank as well. -/
theorem inputWord_length (c : Binary.Config Q) :
    (inputWord M c).length =
      2^(Words.depth (exponent M.states.length) + 1) + 5 +
        Words.half (target M).costExp * 2 * ((target M).period * (packets M c).length) := by
  simp only [inputWord, word, queue, length_append, length_cons, length_nil, length_replicate,
    program_cells, payload_length]
  omega

end UTMs.Binary14

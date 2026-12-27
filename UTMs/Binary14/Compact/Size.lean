module

public import UTMs.Binary14.Compact.Universal

/-!
# Exact cell counts without building the tape

The rules use 21 tags per letter and five delays. The lookup table is
indexed by binary addresses, so doubling the number of source states
usually doubles the size, with an additional factor of two when the
signals cross a power-of-two boundary.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List
open Result (initial initial_length entry Short)

def exponent (states : ℕ) :=
  let n := 47 + 420*states
  let d := Nat.clog 2 ((n+7)/8)
  8 + d + Nat.clog 2 (2*(3+d)+11)

def size (states letters : ℕ) (b : Bool) :=
  let H := 2^exponent states
  (512 + 624*letters + 78*b.toNat)*H + bias H letters + 5

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

theorem labels : (target M).size = 47 + 420*M.states.length := by
  change 5 + 21*(Binary.alphabet M).length = _
  rw [Binary.alphabet, length_cons, length_cons, Counter.uniform_length (m := 20) (fun _ => rfl)]
  omega

theorem scale_eq : (target M).scale = exponent M.states.length := by
  simp only [Rules.scale, Rules.exp, Rules.k, Rules.rank, labels, exponent]

theorem program_cells :
    (pairs (target M).storeWord).length = 512*2^exponent M.states.length := by
  rw [Rules.program_cells, Rules.depth, scale_eq, Nat.pow_succ, Nat.pow_add]
  rw [show (2:ℕ)^8 = 256 from rfl]; omega

theorem one_state_program_cells (hs : M.states.length = 1) :
    (pairs (target M).storeWord).length = 2^28 := by
  rw [program_cells, hs]; decide +kernel

omit [DecidableEq Q] in
theorem initial_short (c : Binary.Config Q) : Short (initial c) := by
  intro e he
  rw [initial, mem_map] at he
  obtain ⟨_,_,rfl⟩ := he
  rfl

theorem cell_units : (target M).cells = 156*2^exponent M.states.length ∧
    2*(target M).unitSize = 39*2^exponent M.states.length := by
  rw [← scale_eq, ← Rules.scale_eq, Rules.cells, Rules.unitSize]; omega

theorem input_length (c : Binary.Config Q) :
    (inputWord M c).length = size M.states.length (initial c).length c.tape.read := by
  have hp := program_cells M
  rw [Rules.program_cells] at hp
  have h₁ : (state c.tape.read (initial c)).data.length = 4*(initial c).length :=
    short_length (initial_short c)
  have h₂ : (state c.tape.read (initial c)).pos = 2*c.tape.read.toNat := by
    change phase _ = _
    cases c.tape.read <;> rfl
  change ((target M).input _ _).length = _
  rw [Rules.input_length, hp, (cell_units M).1, (cell_units M).2, h₁, h₂, scale_eq, size]
  simp only [Nat.add_mul]
  have h (s n : ℕ) : 156*n*(4*s) = 624*s*n := by
    rw [show 624 = 156*4 from rfl]; ac_rfl
  have b (x n : ℕ) : 2*x*(39*n) = 78*x*n := by rw [show 78 = 2*39 from rfl]; ac_rfl
  rw [h, b]
  omega

theorem size_one_blank : size 1 2 false = 922746887 := by decide +kernel
theorem size_one_set : size 1 2 true = 963641351 := by decide +kernel

end UTMs.Binary14.Compact

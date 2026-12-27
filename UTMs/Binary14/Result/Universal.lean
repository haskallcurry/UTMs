module

public import UTMs.Binary14.Result.Simulation

/-!
# Functional universality of the fourteen-state binary machine

The input translator compiles a finite binary machine and its starting
configuration to one word. An initial gap offsets the count so that the
final output can be read without any information about the input or the
simulated program. Both divergence and numerical output are preserved.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open List StateTransition
open Binary (middle number)
open Binary.Letter

variable {Q : Type}

def entry (x : Binary.Letter Q) : Entry (Binary.Letter Q) := ⟨x, false, false⟩

def initial (c : Binary.Config Q) : Entries Q :=
  let xs := middle c
  (xs ++ replicate (2 ^ Nat.clog 2 xs.length - xs.length) dummy).map entry

theorem initial_letters (c : Binary.Config Q) :
    letters (initial c) = middle c ++
      replicate (2 ^ Nat.clog 2 (middle c).length - (middle c).length) dummy := by
  simp [letters, initial, entry, Function.comp_def]

theorem initial_length (c : Binary.Config Q) :
    (initial c).length = 2 ^ Nat.clog 2 (middle c).length := by
  rw [← length_letters, initial_letters, length_append, length_replicate]
  exact Nat.add_sub_of_le (Nat.le_pow_clog (by decide) _)

theorem initial_ready (c : Binary.Config Q) : Ready c (initial c) := by
  constructor
  · have hm : Binary.clean (middle c) = middle c := by
      apply filter_eq_self.mpr
      intro x hx
      simp only [middle, Binary.cells, mem_append, mem_singleton, mem_replicate] at hx
      rcases hx with ((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) | rfl <;> rfl
    rw [initial_letters, Binary.clean_append, hm]
    simp [Binary.clean, Binary.real]
  · rw [initial_letters]
    exact ⟨_, rfl⟩

namespace Encoding

open Words Counter

variable {α : Type} [DecidableEq α] (T : Table α)

/-- A fixed program for the packet table. -/
def program := Grill13.encode (depth T.costExp) (commands (half T.costExp) T.program)

def payload (c : Counter.Cfg α) :=
  data (half T.costExp) (c.data.flatMap T.packet ++ replicate (c.pos*T.unitSize) false)

def word (n : ℕ) (c : Counter.Cfg α) :=
  pairs (program T) ++ false :: queue (T.cells*n + 2) (payload T c)

def start (n : ℕ) (c : Counter.Cfg α) :=
  back .L (memory (program T)) (queue (T.cells*n + 2) (payload T c))

theorem timed (n : ℕ) (c : Counter.Cfg α) (hq : c.pos < 18) : T.Timed n c (start T n c) := by
  refine ⟨hq, _, replicate (c.pos*T.unitSize) false, 0, T.packed_input c.data, length_replicate, ?_⟩
  simp only [start, program, payload, layout, running, store, replicate_zero, nil_append]

/-- Starting at the leftmost 1 or the delimiter gives the very same final tape. -/
theorem left_start (n : ℕ) (c : Counter.Cfg α) :
    eval machine.step (Binary.input .L (word T n c)) = eval machine.step (start T n c) := by
  have hp : program T ≠ [] := packed_ne_nil (program_size T.program_cost)
  let r := queue (T.cells*n + 2) (payload T c)
  have h₁ : Reaches step (Binary.input .L (word T n c))
      (back .L [false] (pairs (program T) ++ false :: r)) := by
    unfold word
    obtain ⟨b, u, he⟩ := exists_cons_of_ne_nil hp
    rw [he]; exact .single rfl
  have h₂ : Reaches step (start T n c)
      (back .L [false] (pairs (program T) ++ false :: r)) :=
    (enter_program (program T) [false] r hp).to_reflTransGen
  exact (reaches_eval h₁).trans (reaches_eval h₂).symm

theorem first_bit (n : ℕ) (c : Counter.Cfg α) : (word T n c).head? = some true := by
  have hp : program T ≠ [] := packed_ne_nil (program_size T.program_cost)
  obtain ⟨b, u, he⟩ := exists_cons_of_ne_nil hp
  rw [word, he]; rfl

end Encoding

variable [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

def inputWord :=
  Encoding.word (target M) (496*(initial c).length) (state c.tape.read (initial c))

theorem first_bit : (inputWord M c).head? = some true := Encoding.first_bit _ _ _

theorem represents :
    Represents M c (Encoding.start (target M) (496*(initial c).length)
      (state c.tape.read (initial c))) :=
  ⟨initial c, _, initial_ready c, initial_length c,
    Encoding.timed _ _ _ (Expansion.phase_lt _)⟩

/-- Equality of partial numerical results, with one decoder for all programs. -/
theorem universal :
    (eval machine.step (Binary.input .L (inputWord M c))).map (fun t => decode t.tape) =
      (eval M.step c).map answer := by
  rw [inputWord, Encoding.left_start]
  exact (represents M c).correct

theorem halts_iff :
    Halts machine.step (Binary.input .L (inputWord M c)) ↔ Halts M.step c := by
  unfold Halts
  rw [inputWord, Encoding.left_start]
  exact (represents M c).halts_iff

end UTMs.Binary14.Result

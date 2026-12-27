module

public import UTMs.Binary14.Result.Prefix

/-!
# An input with a fixed prefix, one repeated block and a fixed suffix

Only the right-stack block count varies. The preamble belongs to the
simulated source, so no additional input fields are needed.
-/

@[expose] public section

namespace UTMs.Binary14.Result.Repeat

open List StateTransition
open Binary.Letter Binary.Kind
open Repetition (embed)

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (q : Q)

/-- A finite list of explicit blanks on the left has no effect on a result. -/
theorem padded_result (xs : List Bool) :
    (eval M.step (padded q xs)).map answer = (eval M.step (Binary.input q xs)).map answer := by
  have he : Binary.middle (padded q xs) = Binary.middle (Binary.input q xs) := by
    simp only [Binary.middle, Binary.cells, padded, Binary.input, Tape.atRight,
      number_zeros, Binary.number]
  have hw : inputWord M (padded q xs) = inputWord M (Binary.input q xs) := by
    simp only [inputWord, initial, he]
    rfl
  rw [← universal M, ← universal M, hw]

theorem output (xs : List Bool) :
    compute read (word (strip M q) (start xs)) = (eval M.step (Binary.input q xs)).map answer := by
  rw [← padded_result M q]
  by_cases hh : Halts M.step (padded q xs)
  · obtain ⟨d, hd⟩ := Part.dom_iff_mem.mp hh
    obtain ⟨hr, hstop⟩ := mem_eval.mp hd
    obtain ⟨n, hn, hl⟩ := embed_run q hr
    have hu : runFor (strip M q).step (xs.length+5+n) (start xs) = some (embed d) := by
      rw [runFor_add, enter M q, Option.bind_some, hn]
    have hv : answer (embed d) < 2^(xs.length+5+n) := by
      refine (BinaryWords.number_lt (d.tape.read :: d.tape.right)).trans_le
        (Nat.pow_le_pow_right (by decide) ?_)
      rw [length_cons]
      rw [padded, Tape.atRight] at hl
      simp only [length_tail] at hl
      omega
    have hs : (strip M q).step (embed d) = none := by rw [embed_step, hstop]; rfl
    have hb := log_size (Q := Q) xs
    rw [correct hu hs (odd xs) (by omega) hv, Part.eq_some_iff.mpr hd]
    rfl
  · have hn := mt ((halts_iff (strip M q) (start xs)).trans (enter_halts M q xs)).mp hh
    exact Part.ext (fun v => iff_of_false (fun h => hn h.choose) (fun h => hh h.choose))

theorem payload (c : Binary.Config Q) :
    Encoding.payload (target M) (state c.tape.read (entries c)) =
      (Binary.middle c).flatMap (encodeLetter M) ++ padBits M c.tape.read := by
  unfold Encoding.payload state row entries encodeLetter padBits
  simp only [Words.data, flatMap_append, flatMap_map, flatMap_assoc]

def piece (k : Binary.Kind) := encodeLetter (strip M q) (broadcast none k)

def leftWord :=
  pairs (Encoding.program (target (strip M q))) ++ [false, true, true, false] ++ piece M q header

def rightWord := piece M q trailer ++ padBits (strip M q) true ++ [false]

omit [DecidableEq Q] in
private theorem layout (xs : List Bool) (p l : List Bool) (k : ℕ)
    (f : Binary.Letter (Option Q) → List Bool) :
    pairs p ++ false :: queue (k*0+2) ((Binary.middle (start xs)).flatMap f ++ l) =
      (pairs p ++ [false, true, true, false] ++ f (broadcast none header)) ++
        copies (count xs) (f (broadcast none R)) ++ (f (broadcast none trailer) ++ l ++ [false]) := by
  simp only [start, Binary.middle, Binary.cells, count,
    Binary.number, replicate_zero, append_nil, flatMap_append, flatMap_cons, flatMap_nil,
    Repetition.flatMap_replicate, queue, Nat.mul_zero, Nat.zero_add,
    show replicate 2 true = [true, true] from rfl, append_assoc, cons_append, nil_append]

theorem shape (xs : List Bool) :
    word (strip M q) (start xs) =
      leftWord M q ++ copies (count xs) (piece M q R) ++ rightWord M q := by
  rw [word, Encoding.word, payload]
  exact layout xs _ _ _ (encodeLetter (strip M q))

theorem first : (leftWord M q).head? = some true := by
  have hp : Encoding.program (target (strip M q)) ≠ [] :=
    packed_ne_nil (Words.program_size (target (strip M q)).program_cost)
  obtain ⟨_, _, he⟩ := exists_cons_of_ne_nil hp
  rw [leftWord, he]; rfl

theorem nonempty : piece M q R ≠ [] := by
  intro h
  have he := congrArg List.length h
  unfold piece encodeLetter at he
  rw [length_nil, data_length, Counter.uniform_length
    (fun x => ((target (strip M q)).packet_ok x).1), length_block] at he
  have hp := (target (strip M q)).period_pos
  exact (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by decide))
    (Nat.mul_pos hp (show 0 < (18 : ℕ) by decide))).ne' he

/-- A single input repetition count suffices for arbitrary binary machines. -/
theorem universal (xs : List Bool) :
    compute read (leftWord M q ++ copies (count xs) (piece M q R) ++ rightWord M q) =
      (eval M.step (Binary.input q xs)).map answer := by
  rw [← shape]; exact output M q xs

end UTMs.Binary14.Result.Repeat

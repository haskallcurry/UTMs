module

public import UTMs.Binary14.Size

/-!
# Varying just one repetition count

There exist three fixed binary strings u, v, w for which the set of n
such that the machine halts on u v^n w is RE-complete. The head starts
in L at the leftmost one. A new entry state of the *source* moves right
from a blank, so only the number on its right stack varies.
-/

@[expose] public section

namespace UTMs.Binary14

open List StateTransition

namespace Repetition

open Binary

variable {Q : Type} (M : Binary.Machine Q) (q : Q)

/-- The extra source state makes the initial scanned bit independent of the input. -/
def enter : Binary.Machine (Option Q) where
  states := none :: M.states.map some
  covers s := by
    cases s with
    | none => exact mem_cons_self
    | some r => exact mem_cons_of_mem _ (mem_map.mpr ⟨r, M.covers r, rfl⟩)
  table
    | none, _ => some ⟨false, .right, some q⟩
    | some r, b => (M.table r b).map fun a => ⟨a.write, a.move, some a.next⟩

def embed (c : Binary.Config Q) : Binary.Config (Option Q) := ⟨some c.state, c.tape⟩

theorem embed_step (c : Binary.Config Q) :
    (enter M q).step (embed c) = (M.step c).map embed := by
  simp only [Binary.Machine.step, Binary.Machine.fetch, enter, embed]
  cases M.table c.state c.tape.read <;> rfl

theorem embed_halts (c : Binary.Config Q) :
    Halts (enter M q).step (embed c) ↔ Halts M.step c := by
  have h : Simulates M.step (enter M q).step (fun c d => d = embed c) := by
    constructor
    · rintro a _ b rfl hab
      exact ⟨embed b, rfl, .single (by rw [embed_step, hab]; rfl)⟩
    · rintro a _ rfl ha
      exact halts_now (by rw [embed_step, ha]; rfl)
  exact h.halts_iff rfl

/-- An explicit blank on the left represents the same stack number as an empty list. -/
theorem enter_halts (xs : List Bool) :
    Halts (enter M q).step (input none (false :: xs)) ↔ Halts M.step (input q xs) := by
  classical
  let c : Binary.Config Q := ⟨q, UTMs.Tape.atRight false [false] xs⟩
  have hs : Reaches (enter M q).step (input none (false :: xs)) (embed c) := .single rfl
  have he : compile M c = compile M (input q xs) := rfl
  rw [Halts, reaches_eval hs]
  exact (embed_halts M q c).trans ((universal M c).symm.trans (he ▸ universal M (input q xs)))

theorem flatMap_replicate {α β : Type} (f : α → List β) (x : α) (n : ℕ) :
    (replicate n x).flatMap f = copies n (f x) := by simp [copies, flatMap_def]

theorem copies_primrec (v : List Bool) : Primrec fun n => copies n v := by
  have h : Primrec fun n => (range n).flatMap (fun _ => v) :=
    Primrec.list_flatMap Primrec.list_range (Primrec.const v).to₂
  apply h.of_eq
  intro n
  simp [copies, flatMap_def]

open Binary.Kind Binary.Letter

variable [DecidableEq Q]

def piece (k : Binary.Kind) :=
  letterBlock (enter M q) (main none false k)

def fixedLeft := pairs (program (enter M q)) ++ [false, true, true, false] ++ piece M q header

def fixedRight := piece M q trailer ++ [false]

omit [DecidableEq Q] in
private theorem shape (p : List Bool) (f : Binary.Letter (Option Q) → List Bool)
    (xs : List Bool) :
    word p ((initial (input none (false :: xs))).flatMap f) =
      (pairs p ++ [false, true, true, false] ++ f (main none false header)) ++
      copies (number xs) (f (main none false R)) ++ (f (main none false trailer) ++ [false]) := by
  simp only [input, UTMs.Tape.atRight, headD_cons, tail_cons, initial, cells, number,
    replicate_zero, append_nil, flatMap_append, flatMap_cons, flatMap_nil,
    flatMap_replicate, word, queue, append_assoc,
    show replicate 2 true = [true, true] from rfl, cons_append, nil_append]

theorem encode (xs : List Bool) :
    inputWord (enter M q) (input none (false :: xs)) =
      fixedLeft M q ++ copies (number xs) (piece M q R) ++ fixedRight M q := by
  rw [inputWord, payload_eq, blocks, ite_eq_right (by intro h; cases h)]
  exact shape _ _ _

theorem letterBlock_ne_nil (y : Binary.Letter Q) : letterBlock M y ≠ [] := by
  intro h
  have he := congrArg List.length h
  unfold letterBlock at he
  rw [length_nil, data_length, Counter.uniform_length (fun x => ((Compiler.target M).packet_ok x).1),
    Expansion.length_block] at he
  have ht := (Compiler.target M).period_pos
  unfold Words.half at he
  exact (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
    (Nat.mul_pos ht (by decide))).ne' he

theorem nonempty : piece M q R ≠ [] := letterBlock_ne_nil _ _

theorem first : (fixedLeft M q).head? = some true := by
  unfold fixedLeft
  obtain ⟨_, _, h⟩ := exists_cons_of_ne_nil (program_ne_nil (enter M q))
  rw [h]; rfl

end Repetition

open Repetition

/-- The only variable part of the tape is the number of copies of one fixed block. -/
theorem repetition_complete :
    ∃ u v w : List Bool, u.head? = some true ∧ v ≠ [] ∧
      REComplete (fun n => Halts machine.step (Binary.input .L (u ++ copies n v ++ w))) := by
  classical
  obtain ⟨Q, M, q, xs, hxs, hh⟩ := Binary.Realizable.of_partrec universalEval_partrec
  let u := fixedLeft M q
  let v := piece M q .R
  let w := fixedRight M q
  refine ⟨u, v, w, first M q, nonempty M q, ?_⟩
  have hp : Primrec fun n => u ++ copies n v ++ w :=
    Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const u) (copies_primrec v))
      (Primrec.const w)
  have hr := input_complete.re
  unfold REPred at hr
  apply universalEval_complete.transfer (hr.comp hp.to_comp) (Binary.number_primrec.comp hxs)
  intro n
  have hu := universal_input (enter M q) (Binary.input none (false :: xs n))
  rw [Repetition.encode] at hu
  exact (hu.trans ((enter_halts M q _).trans (hh n))).symm

end UTMs.Binary14

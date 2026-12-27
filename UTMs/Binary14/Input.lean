module

public import UTMs.Binary14.Completeness

/-!
# Starting at the leftmost input symbol

The initial L sweep from the delimiter and one L step from the first
guard arrive at exactly the same configuration. Thus the usual binary
input convention also gives a recursively enumerable complete halting set.
-/

@[expose] public section

namespace UTMs.Binary14

open List StateTransition Compiler

/-- All input cells are at or to the right of the initial head. -/
def word (prog bs : List Bool) := pairs prog ++ false :: queue 2 bs

theorem word_primrec (prog : List Bool) : Primrec (word prog) := by
  open Primrec in
    exact list_append.comp (const (pairs prog))
      (list_cons.comp (const false) (list_append.comp (const (replicate 2 true))
        (list_cons.comp (const false) (list_append.comp .id (const [false])))))

theorem left_start {prog : List Bool} (hp : prog ≠ []) (bs : List Bool) :
    Halts machine.step (Binary.input .L (word prog bs)) ↔ Halts machine.step (start prog bs) := by
  have h₁ : Reaches step (Binary.input .L (word prog bs))
      (back .L [false] (pairs prog ++ false :: queue 2 bs)) := by
    obtain ⟨b, u, rfl⟩ := exists_cons_of_ne_nil hp
    exact .single rfl
  have h₂ : Reaches step (start prog bs) (back .L [false] (pairs prog ++ false :: queue 2 bs)) :=
    (enter_program prog [false] (queue 2 bs) hp).to_reflTransGen
  change Halts step _ ↔ Halts step _
  unfold Halts
  rw [reaches_eval h₁, reaches_eval h₂]

variable {Q : Type} [DecidableEq Q]

theorem program_ne_nil (M : Binary.Machine Q) : program M ≠ [] :=
  packed_ne_nil (Words.program_size (target M).program_cost)

def inputWord (M : Binary.Machine Q) (c : Binary.Config Q) :=
  word (program M) (payload M c)

theorem inputWord_primrec (M : Binary.Machine Q) (q : Q) :
    Primrec fun w => inputWord M (Binary.input q w) :=
  (word_primrec _).comp (payload_primrec M q)

/-- A single finite word starting with one on an otherwise blank tape. -/
theorem first_bit (M : Binary.Machine Q) (c : Binary.Config Q) :
    (inputWord M c).head? = some true := by
  unfold inputWord word
  obtain ⟨_, _, h⟩ := exists_cons_of_ne_nil (program_ne_nil M)
  rw [h]; rfl

theorem universal_input (M : Binary.Machine Q) (c : Binary.Config Q) :
    Halts machine.step (Binary.input .L (inputWord M c)) ↔ Halts M.step c := by
  have h := universal M c
  rw [compile_layout] at h
  exact (left_start (program_ne_nil M) _).trans h

theorem input_primrec : Primrec (Binary.input State.L) := by
  open Primrec in
    have hh : Primrec fun w : List Bool => w.headD false :=
      (option_getD.comp list_head? (const false)).of_eq fun _ => headD_eq_head?_getD.symm
    exact Cfg.primrec_mk (const State.L) (const []) hh list_tail

/-- RE-completeness with a designated starting state and no input to the left. -/
theorem input_complete :
    REComplete (fun w => Halts machine.step (Binary.input .L w)) := by
  classical
  obtain ⟨Q, M, q, w, hw, h⟩ := Binary.Realizable.of_partrec universalEval_partrec
  have h₀ : REPred (fun w => Halts machine.step (Binary.input .L w)) := by
    have h₁ := halting_re
    unfold REPred at h₁ ⊢
    exact h₁.comp input_primrec.to_comp
  apply universalEval_complete.transfer h₀ ((inputWord_primrec M q).comp hw)
  intro n
  exact ((universal_input M (Binary.input q (w n))).trans (h n)).symm

theorem input_undecidable :
    ¬ComputablePred (fun w => Halts machine.step (Binary.input .L w)) := input_complete.undecidable

end UTMs.Binary14

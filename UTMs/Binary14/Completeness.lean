module

public import UTMs.Binary14.Universal
public import UTMs.Computability.Complete
public import UTMs.Computability.Halting
public import UTMs.Computability.Queue

/-!
# A single program with a complete halting set

The start state and the entire tape to the left of the queue can be
fixed. Every recursively enumerable predicate reduces by a primitive
recursive input map to halting with this fixed program.
-/

@[expose] public section

namespace UTMs.Binary14

open Compiler List

noncomputable instance : Primcodable State := Primcodable.ofEquiv _ (Fintype.equivFin State)

/-- Halting on arbitrary finite configurations is recursively enumerable. -/
theorem halting_re : REPred (Halts machine.step) := by
  let m : Machine Bool State := ⟨false, fun q b =>
    match table q b with
    | none => ⟨b, .right, none⟩
    | some a => ⟨a.write, a.move, some a.next⟩⟩
  have he : machine.step = m.step := by
    funext c
    change (table c.state c.tape.read).map _ = _
    simp only [Machine.step, Machine.tick, m]
    cases table c.state c.tape.read <;> rfl
  rw [he]
  exact m.halting_re

/-- The head starts on the program delimiter, with an initial gap of two. -/
def start (program bits : List Bool) : Config := back .L (memory program) (queue 2 bits)

theorem start_primrec (prog : List Bool) : Primrec (start prog) := by
  open Primrec in
    exact Cfg.primrec_mk (const State.L) (const ((pairs prog).reverse ++ [false])) (const false)
      (list_append.comp (const (replicate 2 true))
        (list_cons.comp (const false) (list_append.comp .id (const [false]))))

theorem start_re (prog : List Bool) : REPred (fun bs => Halts machine.step (start prog bs)) := by
  have h := halting_re
  unfold REPred at h ⊢
  exact h.comp (start_primrec prog).to_comp

variable {Q : Type} [DecidableEq Q]

/-- The prefix-XOR memory is independent of the source tape. -/
def program (M : Binary.Machine Q) : List Bool :=
  let T := target M
  Grill13.encode (Words.depth T.costExp) (Words.commands (Words.half T.costExp) T.program)

def payload (M : Binary.Machine Q) (c : Binary.Config Q) : List Bool :=
  let T := target M
  Words.data (Words.half T.costExp) ((packets M c).flatMap T.packet)

theorem init_layout (z : ℕ) (p : Words.Program) (xs : Words.Word) :
    Words.init z p xs = start (Grill13.encode (Words.depth z) (Words.commands (Words.half z) p))
      (Words.data (Words.half z) xs) := by
  simp only [Words.init, Words.layout, running, store, replicate_zero, nil_append, start]

theorem compile_layout (M : Binary.Machine Q) (c : Binary.Config Q) :
    compile M c = start (program M) (payload M c) :=
  init_layout _ _ _

/-- Physical encoding of one Genera Tag symbol at the start of a generation. -/
def letterBlock (M : Binary.Machine Q) (y : Binary.Letter Q) :=
  let T := target M
  Words.data (Words.half T.costExp) ((Expansion.block y 18).flatMap T.packet)

theorem payload_eq (M : Binary.Machine Q) (c : Binary.Config Q) :
    payload M c = Binary.blocks M (letterBlock M) c := by
  unfold Binary.blocks payload packets
  split
  · rfl
  · unfold letterBlock
    simp only [Words.data, flatMap_assoc]

theorem payload_primrec (M : Binary.Machine Q) (q : Q) :
    Primrec fun w => payload M (Binary.input q w) :=
  (Binary.blocks_primrec M q _).of_eq fun _ => (payload_eq M _).symm

theorem compile_primrec (M : Binary.Machine Q) (q : Q) :
    Primrec fun w => compile M (Binary.input q w) :=
  ((start_primrec (program M)).comp (payload_primrec M q)).of_eq fun _ => (compile_layout _ _).symm

/-- A single finite binary program suffices for all recursively enumerable
predicates. Only the finite bit string at the right varies. -/
theorem fixed_program_complete :
    ∃ prog : List Bool, REComplete (fun bs => Halts machine.step (start prog bs)) := by
  classical
  obtain ⟨Q, M, q, w, hw, h⟩ := Binary.Realizable.of_partrec universalEval_partrec
  refine ⟨program M, ?_⟩
  apply universalEval_complete.transfer (start_re _) ((payload_primrec M q).comp hw)
  intro n
  have hu := universal M (Binary.input q (w n))
  rw [compile_layout] at hu
  exact (hu.trans (h n)).symm

theorem halting_complete : REComplete (Halts machine.step) := by
  obtain ⟨prog, h⟩ := fixed_program_complete
  exact h.transfer halting_re (start_primrec prog) fun _ => Iff.rfl

theorem halting_undecidable : ¬ComputablePred (Halts machine.step) :=
  halting_complete.undecidable

end UTMs.Binary14

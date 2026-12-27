module

public import UTMs.Computability.Complete
public import UTMs.Computability.Halting
public import UTMs.Computability.Queue
public import UTMs.Grill13.Universal

/-!
# A fixed program with a complete halting set

Even when the left side of the tape is fixed, varying only the finite
binary queue suffices for all recursively enumerable predicates. The
translations of inputs are primitive recursive in Mathlib's sense.
-/

@[expose] public section

namespace UTMs.Grill13

noncomputable instance : Primcodable Sym := Primcodable.ofEquiv _ (Fintype.equivFin Sym)

/-- All variation is confined to the binary queue between `>` and `e`. -/
theorem init_primrec (ks : List ℕ) : Primrec (init ks) := by
  have h : Primrec (List.map idleBit) :=
    Primrec.list_map .id ((Primrec.dom_bool idleBit).comp Primrec.snd).to₂
  exact Cfg.primrec_mk (Primrec.const true) (Primrec.const _) (Primrec.const Sym.gt)
    (Primrec.list_append.comp h (Primrec.const [Sym.e]))

theorem init_re (ks : List ℕ) : REPred (fun bs => Halts machine.step (init ks bs)) := by
  have h := machine.halting_re
  unfold REPred at h ⊢
  exact h.comp (init_primrec ks).to_comp

/-- A fixed binary source machine induces a primitive recursive map on
input words, even though its queue can be exponentially larger. -/
theorem compile_primrec {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (q : Q) :
    Primrec (fun w => compile M (Binary.input q w)) :=
  (init_primrec _).comp (Binary.queue_primrec M q)

/-- A single cyclic program suffices. Every recursively enumerable predicate
has a primitive recursive many-one reduction to halting with this program. -/
theorem fixed_program_complete :
    ∃ ks : List ℕ, ks ≠ [] ∧ REComplete (fun bs => Halts machine.step (init ks bs)) := by
  classical
  obtain ⟨Q, M, q, w, hw, h⟩ := Binary.Realizable.of_partrec universalEval_partrec
  refine ⟨Binary.program M, (Binary.grammar M).program_ne_nil, ?_⟩
  apply universalEval_complete.transfer (init_re _) ((Binary.queue_primrec M q).comp hw)
  intro n
  exact ((universal M (Binary.input q (w n))).trans (h n)).symm

/-- Completeness also holds on the full space of finite configurations. -/
theorem halting_complete : REComplete (Halts machine.step) := by
  obtain ⟨ks, _, h⟩ := fixed_program_complete
  exact h.transfer machine.halting_re (init_primrec ks) fun _ => Iff.rfl

theorem halting_undecidable : ¬ComputablePred (Halts machine.step) :=
  halting_complete.undecidable

end UTMs.Grill13

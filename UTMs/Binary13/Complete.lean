module

public import UTMs.Binary13.Effective

/-!
# One fixed program with a complete halting set

All the information about the varying input goes on the queue.
The tape outside the finite binary input is blank in both directions.
-/

@[expose] public section

namespace UTMs.Binary13

open List

noncomputable instance : Primcodable State := Primcodable.ofEquiv _ (Fintype.equivFin State)

theorem halting_re : REPred (Halts step) := by
  let m : Machine Bool State := ⟨false, fun q b =>
    match table q b with
    | none => ⟨b, .right, none⟩
    | some a => ⟨a.write, a.move, some a.next⟩⟩
  have he : step = m.step := by
    funext c
    change (table c.state c.tape.read).map _ = _
    simp only [Machine.step,Machine.tick,m]
    cases table c.state c.tape.read <;> rfl
  rw [he]
  exact m.halting_re

theorem start_primrec : Primrec start := by
  open Primrec in
    have hh : Primrec fun w : List Bool => w.headD false :=
      (option_getD.comp list_head? (const false)).of_eq fun _ => headD_eq_head?_getD.symm
    exact Cfg.primrec_mk (const State.L) (const []) hh list_tail

theorem words_re : REPred fun w => Halts step (start w) := by
  have h := halting_re
  unfold REPred at h ⊢
  exact h.comp start_primrec.to_comp

theorem fixed_program_complete :
    ∃ P : Period, REComplete (fun bs => Halts step (start (P.input bs))) := by
  classical
  obtain ⟨Q,M,q,w,hw,h⟩ := Binary.Realizable.of_partrec universalEval_partrec
  let D := hardware M
  refine ⟨D.period,?_⟩
  have hr : REPred (fun bs => Halts step (start (D.period.input bs))) := by
    have h' := words_re
    unfold REPred at h' ⊢
    exact h'.comp D.period.input_primrec.to_comp
  apply universalEval_complete.transfer hr ((Stack.payload_primrec D q).comp hw)
  intro n
  exact ((Stack.halts D (Binary.input q (w n))).trans (h n)).symm

theorem words_complete : REComplete (fun w => Halts step (start w)) := by
  obtain ⟨P,h⟩ := fixed_program_complete
  exact h.transfer words_re P.input_primrec fun _ => Iff.rfl

theorem halting_complete : REComplete (Halts step) :=
  words_complete.transfer halting_re start_primrec fun _ => Iff.rfl

theorem words_undecidable : ¬ ComputablePred (fun w => Halts step (start w)) :=
  words_complete.undecidable

theorem halting_undecidable : ¬ ComputablePred (Halts step) :=
  halting_complete.undecidable

theorem first_bit {Q : Type} (M : Binary.Machine Q) (c : Binary.Config Q) :
    (word M c).head? = some true := by
  let P := (hardware M).period
  have hn : program P.d 0 (code P.groups) ≠ [] :=
    Binary14.packed_ne_nil ((code_length _).trans P.power)
  obtain ⟨a,u,he⟩ := exists_cons_of_ne_nil hn
  change (P.input (Stack.payload (hardware M) c)).head? = some true
  rw [Period.input,he]
  rfl

end UTMs.Binary13

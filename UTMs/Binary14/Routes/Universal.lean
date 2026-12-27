module

public import UTMs.Binary14.Routes.Simulation
public import UTMs.Binary14.Fixed.Tally

/-!
# A common interpreter for all twelve routes

The proof compares arbitrary tapes started in L. Consequently each
compiler, including the byte-aligned files, has the same behavior on
all twelve machines. Two of them also support the adjacent readout.
-/

@[expose] public section

namespace UTMs.Binary14.Route

open List State StateTransition Watch
open Result (gap)

private theorem read_eq {α β : Type} {f g : α → Option α} {R : α → α → Prop}
    (h : Respects f g R) {x y : α} (hi : R x y) (a b : α → β)
    (hr : ∀ {u v}, R u v → f u = none → b v = a u) :
    (eval g y).map b = (eval f x).map a := by
  apply Part.ext
  intro n
  rw [Part.mem_map_iff,Part.mem_map_iff]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨u,he,hu⟩ := tr_eval_rev h hi hv
    exact ⟨u,hu,(hr he (mem_eval.mp hu).2).symm⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨v,he,hv⟩ := tr_eval h hi hu
    exact ⟨v,hv,hr he (mem_eval.mp hu).2⟩

theorem core_result (p : Route) (t : Tape Bool) (out : ℕ → ℕ) :
    (eval p.tm.step ⟨L,t⟩).map (fun c => out (gap c.tape)) =
      (eval core ⟨L,t⟩).map (fun c => out (gap c.tape)) := by
  apply read_eq (respects p) (init p t)
  intro x y h hs
  have hc := (stop h hs).2
  obtain ⟨_,i,rfl⟩ := h
  simp [image,hc,Compact.Padding.extra,gap]

theorem same_result (p : Route) (t : Tape Bool) (out : ℕ → ℕ) :
    (eval p.tm.step ⟨L,t⟩).map (fun c => out (gap c.tape)) =
      (eval machine.step ⟨L,t⟩).map (fun c => out (gap c.tape)) := by
  have he := core_result (.ll .viaC) t out
  rw [original] at he
  exact (core_result p t out).trans he.symm

theorem equivalent (p : Route) (t : Tape Bool) :
    Halts p.tm.step ⟨L,t⟩ ↔ Halts machine.step ⟨L,t⟩ :=
  Iff.of_eq (congrArg (fun x : Part ℕ => x.Dom) (same_result p t id))

theorem core_tally (p : Route) (t : Tape Bool) :
    tally p.tm.step ⟨L,t⟩ = tally core ⟨L,t⟩ :=
  read_eq (logged_respects p) (x := (⟨L,t⟩,0)) (y := (⟨L,t⟩,0))
    ⟨init p t,rfl⟩ Prod.snd Prod.snd (fun h _ => h.2.symm)

theorem same_tally (p : Route) (t : Tape Bool) :
    tally p.tm.step ⟨L,t⟩ = tally machine.step ⟨L,t⟩ := by
  have he := core_tally (.ll .viaC) t
  rw [original] at he
  exact (core_tally p t).trans he.symm

/-- Count ones immediately left of the head, including the extra marker. -/
def adjacent (t : Tape Bool) := (t.left.takeWhile id).length

theorem adjacent_output (b : Bool) (t : Tape Bool) (out : ℕ → ℕ) :
    (eval (lf b).tm.step ⟨L,t⟩).map (fun c => out (adjacent c.tape - 1)) =
      (eval machine.step ⟨L,t⟩).map (fun c => out (gap c.tape)) := by
  rw [← same_result (lf b),core_result]
  apply read_eq (respects (lf b)) (init (lf b) t)
  intro x y h hs
  have hc := (stop h hs).2
  obtain ⟨_,i,rfl⟩ := h
  simp [image,hc,Compact.Padding.extra,gap,adjacent,mark]

theorem file_universal (p : Route) {Q : Type} [DecidableEq Q] (T : Binary.Machine Q)
    (c : Binary.Config Q) :
    (eval p.tm.step (Binary.input L (Compact.fileWord T c))).map
      (fun z => Compact.readGap (gap z.tape)) = (eval T.step c).map Result.answer := by
  have he := Compact.file_universal T c (r := C) (.inl rfl)
  rw [variant_C] at he
  exact (same_result p _ Compact.readGap).trans he

theorem fixed_complete (p : Route) :
    REComplete (fun k => Halts p.tm.step (Binary.input L (Fixed.input k))) := by
  have he : (fun k => Halts p.tm.step (Binary.input L (Fixed.input k))) =
      (fun k => Halts machine.step (Binary.input L (Fixed.input k))) :=
    funext fun _ => propext (equivalent p _)
  rw [he]
  exact Fixed.complete

/-- The input translator and both output conventions are independent
of the choice of route. Only the repetition count depends on i and n. -/
theorem interpreter :
    ∃ (count : ℕ → ℕ → ℕ) (read readD : ℕ → ℕ),
      Primrec₂ count ∧ Primrec read ∧ Primrec readD ∧ ∀ (p : Route) i n,
        let start := Binary.input L (Fixed.input (count i n))
        let answer := (Denumerable.ofNat Nat.Partrec.Code i).eval n
        (eval p.tm.step start).map (fun z => read (gap z.tape)) = answer ∧
        (tally p.tm.step start).map readD = answer := by
  obtain ⟨k,d,hk,hd,he⟩ := Fixed.interpreter
  refine ⟨k,d,d ∘ Observe.fromD,hk,hd,hd.comp Observe.fromD_primrec,?_⟩
  intro p i n
  have ha := he C (.inl rfl) i n
  have ht := Fixed.with_counter (r := C) (.inl rfl) d (k i n)
  rw [variant_C] at ha ht
  exact ⟨(same_result p _ d).trans ha,
    (congrArg (Part.map (d ∘ Observe.fromD)) (same_tally p _)).trans (ht.trans ha)⟩

end UTMs.Binary14.Route

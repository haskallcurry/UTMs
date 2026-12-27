module

public import UTMs.Binary14.Readback.Capture

/-!
# Full output for the polynomial-time simulation using a recorder

If the source halts, the last requested read is beyond the end of
the physical run. The saved source configuration thus survives cleanup.
Divergence of the physical machine also makes the recorder diverge.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open StateTransition Watch

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (p : Route)
    (c : Binary.Config Q) {k s t : ℕ} {d : Binary.Config Q}

theorem past_end (hr : runFor M.step t c = some d) (hd : M.step d = none)
    (h : Captured M p c t k s d) :
    monitor p.tm.step ((k+s)*period M) (start M c) = Part.none := by
  let v := cursor M c t
  obtain ⟨ht,he⟩ : v.steps = t ∧ v.source = d := cursor_at M c hr
  have hh : Visible M p c v := visible M p c t
  rw [Visible,ht,h.1] at hh
  have hm := Part.some_injective hh
  have heq : k+s = v.packets+jump M v.source v.records v.phase :=
    congrArg (fun z : Point Q => z.1+z.2.2) hm
  obtain ⟨w,_,hl,hk⟩ := (cursor_valid M c t).1.packet
  have hs : M.step v.source = none := he ▸ hd
  have hn : runFor (target M).rules.tick (k+s) (initial M c) = none := by
    rw [heq,runFor_add,hk,Option.bind_some,← hl,counted_end M hs]
  have hq : (initial M c).pos < 4 := Nat.zero_lt_succ _
  have hx := Compact.Rules.measure_none p hq hn
  have hp := h.2.1
  rw [Compact.Rules.measure,ite_eq_right (show k+s ≠ 0 by omega)] at hx
  apply Part.eq_none_iff'.mpr
  intro hg
  obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp hg
  rw [period,start,inputWord] at hz
  rw [Part.eq_some_iff.mpr hz,Part.map_some] at hx
  exact (Part.eq_some_iff.mp hx.symm).choose.elim

theorem saved (hr : runFor M.step t c = some d) (hd : M.step d = none) :
    output M p (inputWord M c) = Part.some d := by
  obtain ⟨k,s,h⟩ := captured M p c hr
  have hh := past_end M p c hr hd h
  obtain ⟨_,_,x,hx,hreach⟩ := h
  rw [Nat.add_mul,monitor_add,Part.eq_some_iff.mpr hx,Part.bind_some] at hh
  have he : Halts p.tm.step (start M c) :=
    (halts M c p).mpr (UTMs.halts_iff.mpr ⟨d,reaches_of_runFor hr,hd⟩)
  have he' : Halts (recording M p) (x,some (d,s*period M)) := by
    unfold Halts
    rw [← reaches_eval hreach]
    exact (Recorder.halts_iff _ _ _ _).mpr he
  obtain ⟨z,hz,hhalt⟩ := UTMs.halts_iff.mp ((Recorder.halts_iff _ _ _ _).mp he')
  obtain ⟨n,hn⟩ := runFor_of_reaches hz
  obtain ⟨r,hk⟩ := Recorder.retain (save M false) p.tm.step hn d hh
  have hv : (z,some (d,r)) ∈ eval (recording M p) (start M c,save M true (inputWord M c)) := by
    refine mem_eval.mpr ⟨hreach.trans (reaches_of_runFor hk),?_⟩
    rw [recording,Recorder.step,hhalt]; rfl
  rw [output,Part.eq_some_iff.mpr hv,Part.bind_some]; rfl

/-- An external observer that sees only the enumeration of the source
states, the input and the actual binary run recovers the full result.
The fourteen-state table still performs every physical transition. -/
theorem recorded_output (N : Binary.Machine Q) (hs : M.states = N.states) :
    output N p (inputWord M c) = eval M.step c := by
  rw [← output_independent M p N hs]
  by_cases hh : Halts M.step c
  · obtain ⟨z,hz⟩ := Part.dom_iff_mem.mp hh
    obtain ⟨hr,hd⟩ := mem_eval.mp hz
    obtain ⟨n,hn⟩ := runFor_of_reaches hr
    exact (saved M p c hn hd).trans (Part.eq_some_iff.mpr hz).symm
  · have hn := mt (halts M c p).mp hh
    have hu := mt (Recorder.halts_iff (save M false) p.tm.step
      (start M c) (save M true (inputWord M c))).mp hn
    rw [output,Part.eq_none_iff'.mpr hu,Part.bind_none,Part.eq_none_iff'.mpr hh]

theorem recorded_answer :
    (output M p (inputWord M c)).map Result.answer = (eval M.step c).map Result.answer := by
  rw [recorded_output M p c M rfl]

end UTMs.Binary14.Poly

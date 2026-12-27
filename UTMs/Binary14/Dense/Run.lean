module

public import UTMs.Binary14.Dense.Modes
public import UTMs.Binary14.Dense.Numeric

/-!
# Bounded source runs and packet runs

The three source runners are unchanged except for the program scale.
For numerical files a low packet limit can be checked before either
unary stack is built.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List StateTransition
open Reduce (Plan Report Correct)
open Reduce.Decision (bit decode)
open Compact (readGap)

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q) (r : Route)

namespace Numeric

def run := Reduce.Numeric.predict M c (layout M).scale

theorem run_correct (fuel : ℕ) :
    Correct M c r (file M c) Result.answer readGap fuel (run M c fuel) := by
  have hh := Compact.run_correct M c (r := State.C) (.inl rfl) fuel
  unfold run Reduce.Numeric.predict
  cases h : Compact.run M c fuel with
  | running =>
    rw [h,Compact.Correct] at hh
    exact hh.1
  | halts t g e y =>
    rw [h,Compact.Correct] at hh
    obtain ⟨hl,⟨d,hd,hs,rfl⟩,_⟩ := hh
    exact ⟨hl,⟨d,hd,hs,rfl⟩,result M c r hd hs⟩

def packets (fuel : ℕ) (timed : Bool) :=
  if fuel < 4*Compact.letters c then none
  else Dense.packets (Reduce.Numeric.plan M) (Compact.target M) (Reduce.Numeric.start c)
    (offset M c) readGap fuel timed

theorem packets_correct (fuel : ℕ) (timed : Bool) :
    Plan.Accurate (Compact.target M) (Reduce.Numeric.start c) readGap (file M c) fuel timed
      (packets M c fuel timed) := by
  rw [packets]
  split
  · rename_i h
    apply Reduce.pending
    have he : (Reduce.Numeric.start c).data.length = 4*(Result.initial c).length :=
      Compact.short_length (Compact.initial_short c)
    rw [he,← Compact.letters_ok]
    exact h
  · exact correct _ readGap (Reduce.Numeric.certified M) (Reduce.Numeric.active M c)
      (padding M c) (Reduce.Numeric.ends M c) fuel timed

theorem output {fuel : ℕ} {timed : Bool} {a : Report} (h : packets M c fuel timed = some a) :
    (eval M.step c).map Result.answer = Part.some a.output := by
  have hs := packets_correct M c fuel timed
  rw [h,Plan.Accurate] at hs
  obtain ⟨_,_,hm,he,_⟩ := hs
  have hu := congrArg (Part.map readGap) (hm Route.base).1
  rw [Part.map_map,Part.map_some,he] at hu
  exact (file_universal M c Route.base).symm.trans hu

end Numeric

omit [DecidableEq Q] in
theorem Decision.predicted {α : Type} (D : Decision M α) {d : Binary.Config Q} {t k fuel : ℕ}
    (hl : t ≤ fuel) (hd : runFor M.step t c = some d) (hs : M.step d = none)
    (hr : runFor D.table.tick k (D.initial c) = some ⟨3,[]⟩) :
    let g := Poly.finalGap D.layout.scale k
    Correct M c r (D.file c) bit decode fuel
      (.halts t g (Compact.totalD D.layout.scale k) (decode g)) := by
  have hm := D.measures c r hr
  refine ⟨hl,⟨d,hd,hs,?_⟩,hm,rfl⟩
  have he := (D.file_universal c r).1
  have hu := congrArg (Part.map Poly.read) hm.1
  rw [Part.map_map,Part.map_some] at hu
  have hv : d ∈ eval M.step c := mem_eval.mpr ⟨reaches_of_runFor hd,hs⟩
  rw [Part.eq_some_iff.mpr hv,Part.map_some] at he
  exact congrArg Bool.toNat (Part.some_injective (he.symm.trans hu))

def soloRun := Solo.predict M c (solo M).layout.scale

theorem solo_correct (fuel : ℕ) :
    Correct M c r ((solo M).file c) bit decode fuel (soloRun M c fuel) := by
  have h := Solo.clock_correct M c fuel
  unfold soloRun Solo.predict
  cases hc : Solo.clock M c fuel with
  | none =>
    rw [hc,Solo.Correct] at h
    exact h
  | some z =>
    obtain ⟨t,k⟩ := z
    rw [hc,Solo.Correct] at h
    obtain ⟨hl,⟨d,hd,hs⟩,hr⟩ := h
    exact (solo M).predicted M c r hl hd hs hr

def polyRun := Reduce.Decision.predict M c (poly M).layout.scale

theorem poly_correct (fuel : ℕ) :
    Correct M c r ((poly M).file c) bit decode fuel (polyRun M c fuel) := by
  let v := Poly.cursor M c fuel
  obtain ⟨h,hl,hs⟩ := Poly.cursor_valid M c fuel
  change v.Valid M c at h
  change v.steps = fuel ∨ M.fetch v.source = none at hs
  unfold polyRun Reduce.Decision.predict
  dsimp only
  cases ha : M.fetch v.source with
  | some a =>
    have ht := hs.resolve_right (by rw [ha]; exact Option.some_ne_none _)
    refine ⟨(v.advance a).source,?_⟩
    rw [← ht]
    exact (h.next ha).1.source
  | none =>
    have hd : M.step v.source = none := by rw [Binary.Machine.step,ha]; rfl
    exact (poly M).predicted M c r hl h.source hd (h.halt hd)

end UTMs.Binary14.Dense

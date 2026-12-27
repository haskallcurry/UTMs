module

public import UTMs.Binary14.Reduce.Export
public import UTMs.Binary14.Reduce.Bound
public import UTMs.Binary14.Compact.Run

/-!
# Predicting the reduced tape's physical measurements

Both runners use the new period and the original packet count.
A still-running verdict certifies a source step past the limit.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce

open List StateTransition
open Result (Verdict answer)
open Compact (letters totalD gapSize packetSteps readGap)

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

def Correct (r : Route) (w : List Bool) (out : Binary.Config Q → ℕ) (read : ℕ → ℕ)
    (fuel : ℕ) : Verdict → Prop
  | .running => ∃ d, runFor M.step (fuel+1) c = some d
  | .halts t g e y => t ≤ fuel ∧
      (∃ d, runFor M.step t c = some d ∧ M.step d = none ∧ out d = y) ∧
      Observed r w g e ∧ read g = y

namespace Numeric

def predict (scale fuel : ℕ) :=
  match Compact.run M c fuel with
  | .running => Verdict.running
  | .halts t _ _ y =>
    let k := packetSteps (letters c) t y
    Verdict.halts t (gapSize scale (letters c) k) (totalD scale k) y

def run := predict M c (rules M).scale

theorem run_correct (r : Route) (fuel : ℕ) :
    Correct M c r (fileWord M c) answer readGap fuel (run M c fuel) := by
  have hh := Compact.run_correct M c (r := State.C) (.inl rfl) fuel
  unfold run predict
  cases h : Compact.run M c fuel with
  | running =>
    rw [h,Compact.Correct] at hh
    exact hh.1
  | halts t g e y =>
    rw [h,Compact.Correct] at hh
    obtain ⟨hl,⟨d,hd,hs,rfl⟩,_⟩ := hh
    exact ⟨hl,⟨d,hd,hs,rfl⟩,result M c r (padding M c) hd hs⟩

end Numeric

namespace Decision

def bit (d : Binary.Config Q) := d.tape.read.toNat
def decode (g : ℕ) := (Poly.read g).toNat

def predict (scale fuel : ℕ) :=
  let v := Poly.cursor M c fuel
  match M.fetch v.source with
  | some _ => Verdict.running
  | none =>
    let k := v.finalCount
    let g := Poly.finalGap scale k
    Verdict.halts v.steps g (totalD scale k) (decode g)

def run := predict M c (rules M).scale

theorem run_correct (r : Route) (fuel : ℕ) :
    Correct M c r (fileWord M c) bit decode fuel (run M c fuel) := by
  let v := Poly.cursor M c fuel
  obtain ⟨h,hl,hs⟩ := Poly.cursor_valid M c fuel
  change v.Valid M c at h
  change v.steps = fuel ∨ M.fetch v.source = none at hs
  unfold run predict
  dsimp only
  cases ha : M.fetch v.source with
  | some a =>
    have ht := hs.resolve_right (by rw [ha]; exact Option.some_ne_none _)
    refine ⟨(v.advance a).source,?_⟩
    rw [← ht]
    exact (h.next ha).1.source
  | none =>
    have hd : M.step v.source = none := by rw [Binary.Machine.step,ha]; rfl
    have hm := measures M c r (padding M c) (h.halt hd)
    refine ⟨hl,⟨_,h.source,hd,?_⟩,hm,rfl⟩
    have he := (file_universal M c r).1
    have hu := congrArg (Part.map Poly.read) hm.1
    rw [Part.map_map,Part.map_some] at hu
    have hv : v.source ∈ eval M.step c := mem_eval.mpr ⟨reaches_of_runFor h.source,hd⟩
    rw [Part.eq_some_iff.mpr hv,Part.map_some] at he
    exact congrArg Bool.toNat (Part.some_injective (he.symm.trans hu))

end Decision

end UTMs.Binary14.Reduce

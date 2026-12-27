module

public import UTMs.Binary14.Dense.Effective
public import UTMs.Binary14.Dense.Size
public import UTMs.Binary14.Solo.Example

/-!
# Physical measurements for a one-step example and a self-simulation

The scale is computed by the exporter. Keep it as a parameter in
these theorems so the kernel does not need to evaluate the search
for equivalent instructions or construct the input file.
-/

@[expose] public section

namespace UTMs.Binary14.Dense.Example

open Compact.Example (source example_run)
open Poly.Example (selfInput)

theorem two (r : Route) :
    let s := (Numeric.layout source).scale
    Reduce.Observed r (Numeric.file source Compact.Example.start) (Compact.gapSize s 2 1580)
      (Compact.totalD s 1580) ∧ Compact.readGap (Compact.gapSize s 2 1580) = 2 := by
  have hh := Compact.run_correct source Compact.Example.start (r := State.C) (.inl rfl) 1
  rw [example_run,Compact.Correct] at hh
  obtain ⟨_,⟨d,hd,hs,hy⟩,_⟩ := hh
  have h := Numeric.result source Compact.Example.start r hd hs
  rw [hy] at h
  exact h

theorem poly_observed {Q : Type} [DecidableEq Q] {M : Binary.Machine Q}
    {c : Binary.Config Q} {a : Poly.Report} (h : Poly.Accurate M c a) (r : Route) :
    let s := (poly M).layout.scale
    Reduce.Observed r ((poly M).file c) (Poly.finalGap s a.packets) (Compact.totalD s a.packets) ∧
      Poly.read (Poly.finalGap s a.packets) = decide (a.packets%2 = 0) :=
  ⟨(poly M).measures c r (k := a.packets) h.1,Poly.read_gap _ _⟩

theorem bit (r : Route) :
    let s := (poly source).layout.scale
    Reduce.Observed r ((poly source).file Compact.Example.start) (Poly.finalGap s 287)
      (Compact.totalD s 287) ∧ Poly.read (Poly.finalGap s 287) = false :=
  poly_observed (Poly.Example.accurate_of_run Poly.Example.by_source) r

theorem observed {Q : Type} [DecidableEq Q] {M : Binary.Machine Q}
    {c : Binary.Config Q} {fuel t k : ℕ} (h : Solo.clock M c fuel = some (t,k)) (r : Route) :
    let s := (solo M).layout.scale
    Reduce.Observed r ((solo M).file c) (Poly.finalGap s k) (Compact.totalD s k) ∧
      Poly.read (Poly.finalGap s k) = decide (k%2 = 0) := by
  have he := Solo.clock_correct M c fuel
  rw [h,Solo.Correct] at he
  exact ⟨(solo M).measures _ r he.2.2,Poly.read_gap _ _⟩

theorem one (r : Route) :
    let s := (solo source).layout.scale
    Reduce.Observed r ((solo source).file Compact.Example.start) (Poly.finalGap s 101)
      (Compact.totalD s 101) ∧ Poly.read (Poly.finalGap s 101) = false :=
  observed Solo.Example.one r

theorem self (r : Route) :
    let s := (solo machine).layout.scale
    Reduce.Observed r ((solo machine).file selfInput) (Poly.finalGap s 13539169)
      (Compact.totalD s 13539169) ∧ Poly.read (Poly.finalGap s 13539169) = false :=
  observed Solo.Example.self_run r

theorem measured (r : Route) (h : (solo machine).layout.scale = 19) :
    Reduce.Observed r ((solo machine).file selfInput) 1107354179862531 1817196563529729 ∧
      Poly.read 1107354179862531 = false := by
  have hh := self r
  dsimp only at hh
  rw [h] at hh
  exact hh

end UTMs.Binary14.Dense.Example

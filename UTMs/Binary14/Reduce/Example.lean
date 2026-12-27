module

public import UTMs.Binary14.Reduce.Execute
public import UTMs.Binary14.Reduce.Effective
public import UTMs.Binary14.Poly.Example

/-!
# Measured examples for any validated choice of classes

These formulas keep the scale symbolic. They do not rely on evaluating
the hash map in the kernel.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce.Example

open Compact.Example (source example_run)
open Poly.Example (selfInput)

theorem two (r : Route) :
    let s := (Numeric.rules source).scale
    Observed r (Numeric.fileWord source Compact.Example.start) (Compact.gapSize s 2 1580)
      (Compact.totalD s 1580) ∧ Compact.readGap (Compact.gapSize s 2 1580) = 2 := by
  have hh := Compact.run_correct source Compact.Example.start (r := State.C) (.inl rfl) 1
  rw [example_run,Compact.Correct] at hh
  obtain ⟨_,⟨d,hd,hs,hy⟩,_⟩ := hh
  have h := Numeric.result source Compact.Example.start r (Numeric.padding _ _) hd hs
  rw [hy] at h
  exact h

theorem bit (r : Route) :
    let s := (Decision.rules source).scale
    Observed r (Decision.fileWord source Compact.Example.start) (Poly.finalGap s 287)
      (Compact.totalD s 287) ∧ Poly.read (Poly.finalGap s 287) = false := by
  have h := Poly.Example.accurate_of_run Poly.Example.by_source
  exact ⟨Decision.measures source Compact.Example.start r (Decision.padding _ _) h.1,Poly.read_gap _ _⟩

theorem self (r : Route) :
    let s := (Decision.rules machine).scale
    Observed r (Decision.fileWord machine selfInput) (Poly.finalGap s 459498145)
      (Compact.totalD s 459498145) ∧ Poly.read (Poly.finalGap s 459498145) = false :=
  ⟨Decision.measures machine selfInput r (Decision.padding _ _) Poly.Example.self_correct.1,Poly.read_gap _ _⟩

end UTMs.Binary14.Reduce.Example

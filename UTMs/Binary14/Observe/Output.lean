module

public import UTMs.Binary14.Observe.Measure

/-!
# Reading the answer without the final tape

On the unpadded inputs, counting D0 events through the halt suffices
to reconstruct the entire output run. If the run diverges, both
partial results are undefined.
-/

@[expose] public section

namespace UTMs.Binary14.Observe

open State StateTransition Result Watch

theorem tally_output {r : State} (h : r = C ∨ r = L ∨ r = M)
    {α : Type} [DecidableEq α] (T : Binary.Machine α) (c : Binary.Config α) :
    (tally (variant r).step (Binary.input L (Repeat.word T c))).map fromD =
      (eval (variant r).step (Binary.input L (Repeat.word T c))).map (fun z => gap z.tape) := by
  by_cases hh : Halts T.step c
  · obtain ⟨d,hd,hs⟩ := UTMs.halts_iff.mp hh
    obtain ⟨t,ht⟩ := runFor_of_reaches hd
    obtain ⟨⟨z,hz,hg⟩,he⟩ := unpadded h ht hs
    rw [he, Part.eq_some_iff.mpr hz]
    exact congrArg Part.some ((fromD_total _ _).trans hg.symm)
  · have hn : ¬Halts (variant r).step (Binary.input L (Repeat.word T c)) :=
      mt ((Variant.equivalent h _).trans (Repeat.halts_iff T c)).mp hh
    have hu := mt (tally_dom _ _).mp hn
    exact Part.ext (fun v => iff_of_false (fun hv => hu hv.choose) (fun hv => hn hv.choose))

end UTMs.Binary14.Observe

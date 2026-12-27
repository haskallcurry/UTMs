module

public import UTMs.Binary14.Compact.Source
public import UTMs.Binary14.Compact.Read
public import UTMs.Binary14.Result.Partrec

/-!
# A compact input for all three fourteen-state tables

The numerical output and divergence agree for every source
configuration. The reader needs only the length of one run of ones
on the halted tape. The initial counter carries the scanned source bit.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List StateTransition
open Result (initial initial_ready initial_length gap answer compute)

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

def inputWord :=
  let T := target M
  T.input (bias (2^T.scale) (initial c).length) (state c.tape.read (initial c))

theorem first_bit : (inputWord M c).head? = some true := (target M).first_bit _ _

theorem halts_iff :
    Halts machine.step (Binary.input .L (inputWord M c)) ↔ Halts M.step c := by
  exact ((target M).input_correct _ _ (phase_lt _)).trans
    ((packet_simulation M).halts_iff ⟨_, initial_ready c, rfl⟩)

theorem read_result {d : Binary.Config Q} (hd : d ∈ eval M.step c) :
    ∃ y ∈ eval machine.step (Binary.input .L (inputWord M c)), readGap (gap y.tape) = answer d := by
  obtain ⟨hr, hh⟩ := mem_eval.mp hd
  obtain ⟨t, ht⟩ := runFor_of_reaches hr
  obtain ⟨k, y, hy, hg, hk, hv⟩ := measure (initial_ready c) ht hh
    (bias (2^(target M).scale) (initial c).length)
  exact ⟨y, hy, read_correct ⟨_, initial_length c⟩ hg hk hv⟩

/-- The compact compiler preserves the same answer as the first output compiler. -/
theorem universal :
    compute readGap (inputWord M c) = (eval M.step c).map answer := by
  by_cases hh : Halts M.step c
  · obtain ⟨d,hd⟩ := Part.dom_iff_mem.mp hh
    obtain ⟨t, ht, he⟩ := read_result M c hd
    rw [compute, Part.eq_some_iff.mpr hd, Part.eq_some_iff.mpr ht]
    exact congrArg Part.some he
  · have hn := mt (halts_iff M c).mp hh
    exact Part.ext (fun v => iff_of_false
      (fun he => hn (he.choose)) (fun he => hh (he.choose)))

open State in
theorem variants {r : State} (h : r = C ∨ r = L ∨ r = State.M) :
    (eval (variant r).step (Binary.input L (inputWord M c))).map
      (fun y => readGap (gap y.tape)) = (eval M.step c).map answer :=
  (Variant.same_result h _ (readGap ∘ gap)).trans (universal M c)

end UTMs.Binary14.Compact

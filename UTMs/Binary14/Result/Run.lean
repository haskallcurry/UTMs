module

public import UTMs.Binary14.Bounded
public import UTMs.Binary14.Access.Packets
public import UTMs.Binary14.Observe.Measure

/-!
# Bounded runs of the numerical compiler

Run the binary source through a user-supplied step limit. A halt
determines the exact D0 count and the length of the result run on the
physical target. Otherwise certify the next scheduled observation.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open State StateTransition Bounded

inductive Verdict where
  | halts (steps gap count value : ℕ)
  | running
  deriving Repr, DecidableEq

variable {α : Type} [DecidableEq α] (T : Binary.Machine α) (c : Binary.Config α)

def done (t y : ℕ) :=
  let s := (Access.letters c).size
  let k := Observe.packetSteps s t y
  let scale := (target T).scale
  Verdict.halts t (Observe.gapSize scale (496*s+k)) (Observe.totalD scale k) y

def run (fuel : ℕ) :=
  let p := search T.step (fun _ => false) fuel 0 c
  if (T.step p.2).isSome then Verdict.running else done T c p.1 (answer p.2)

def Correct (r : State) (fuel : ℕ) : Verdict → Prop
  | .halts t g e y => t ≤ fuel ∧
      (∃ d, runFor T.step t c = some d ∧ T.step d = none ∧ answer d = y) ∧
      Observe.Measured r (Result.inputWord T c) g e ∧ readGap g = y
  | .running => (∃ d, runFor T.step (fuel+1) c = some d) ∧
      ∃ z, z ∈ Watch.monitor (variant r).step (Observe.events T (Access.letters c).size (fuel+1))
        (Binary.input L (Result.inputWord T c))

variable {r : State} (h : r = C ∨ r = L ∨ r = M)
include h

theorem done_correct {t fuel : ℕ} {d : Binary.Config α} (ht : t ≤ fuel)
    (hr : runFor T.step t c = some d) (hd : T.step d = none) :
    Correct T c r fuel (done T c t (answer d)) := by
  have hm := Observe.padded h hr hd
  rw [Access.initial_size] at hm
  refine ⟨ht, ⟨d,hr,hd,rfl⟩, hm, ?_⟩
  obtain ⟨z, hz, hg⟩ := hm.output
  have hs : d ∈ eval T.step c := mem_eval.mpr ⟨reaches_of_runFor hr, hd⟩
  have hv := Variant.result_universal h T c
  rw [Part.eq_some_iff.mpr hz, Part.eq_some_iff.mpr hs] at hv
  rw [← hg]
  exact Part.some_injective hv

theorem run_correct (fuel : ℕ) : Correct T c r fuel (run T c fuel) := by
  obtain ⟨j,hj,he,hr,hn⟩ := search_spec T.step (fun _ => false) fuel 0 c
  let p := search T.step (fun _ => false) fuel 0 c
  change p.1 = 0+j at he
  rw [Nat.zero_add] at he
  change runFor T.step j c = some p.2 at hr
  change false = true ∨ T.step p.2 = none ∨ j = fuel at hn
  change Correct T c r fuel (if (T.step p.2).isSome then .running else done T c p.1 (answer p.2))
  rw [he]
  cases hs : T.step p.2 with
  | none => exact done_correct T c h hj hr hs
  | some d =>
    have hf := (hn.resolve_left (by decide)).resolve_left (by rw [hs]; exact Option.some_ne_none _)
    rw [hf] at hr
    have hu : runFor T.step (fuel+1) c = some d := by
      rw [runFor_add, hr, Option.bind_some, runFor, hs]; rfl
    have hv := Observe.counted_trace T h c (fuel+1)
    rw [Access.initial_size, hu] at hv
    exact ⟨⟨_, hu⟩, present hv⟩

end UTMs.Binary14.Result

module

public import UTMs.Binary14.Fixed.Example
public import UTMs.Binary14.Fixed.Trace
public import UTMs.Binary14.Fixed.Tally
public import UTMs.Binary14.Bounded

/-!
# Bounded execution of the fixed program

A finite source calculation can certify a target halt with exact gap,
prove divergence by entry into the expanding sweep, or report a lower
bound on progress. In particular, running out of fuel never constitutes
a divergence test.
-/

@[expose] public section

namespace UTMs.Binary14.Fixed

open State StateTransition Bounded

/-- This configuration starts the expanding sweep after undoing the
reflection. All symbols beyond the adjacent zero are immaterial. -/
def escaping : Binary.Config Q → Bool
  | ⟨some U, [], false, false :: _⟩ => true
  | _ => false

theorem escaping_diverges {c : Binary.Config Q} (h : escaping c = true) :
    ¬Halts source.step c := by
  unfold escaping at h
  split at h
  · rename_i l
    have hu : ¬ Halts machine.step (Example.sweep l) :=
      Example.escape (m := 0) rfl
    change ¬Halts (mirror (Result.Repeat.strip machine L)).step
      (reflect (Repetition.embed (Example.sweep l)))
    rw [Halts, reflect_eval]
    exact mt (Result.Repeat.embed_halts machine L _).mp hu
  · contradiction

abbrev Point := ℕ × Binary.Config Q

inductive Verdict where
  | halts (steps gap count : ℕ)
  | diverges (steps : ℕ)
  | running
  deriving Repr, DecidableEq

def classify (k : ℕ) (p : Point) : Verdict :=
  if escaping p.2 then .diverges p.1
  else if (source.step p.2).isSome then .running
  else
    let m := Observe.packetSteps (k+2) p.1 (Result.answer p.2)
    .halts p.1 (Observe.gapSize 101 m) (Observe.totalD 101 m)

def run (k fuel : ℕ) := classify k (search source.step escaping fuel 0 (load (bits k)))

/-- A halt specifies the measured length of the physical output run.
At the budget limit the next source step is possible, so even the
next D0 observation is guaranteed to occur. -/
def Correct (r : State) (k fuel : ℕ) : Verdict → Prop
  | .halts t g e => t ≤ fuel ∧
      (∃ d, runFor source.step t (load (bits k)) = some d ∧ source.step d = none) ∧
      Observe.Measured r (input k) g e
  | .diverges t => t ≤ fuel ∧
      (∃ d, runFor source.step t (load (bits k)) = some d ∧ escaping d = true) ∧
      ¬Halts (variant r).step (Binary.input L (input k))
  | .running => (∃ d, runFor source.step (fuel+1) (load (bits k)) = some d) ∧
      ∃ c, c ∈ Watch.monitor (variant r).step (events k (fuel+1)) (Binary.input L (input k))

theorem run_correct {r : State} (h : r = C ∨ r = L ∨ r = M) (k fuel : ℕ) :
    Correct r k fuel (run k fuel) := by
  obtain ⟨j, hj, he, hr, ht⟩ := search_spec source.step escaping fuel 0 (load (bits k))
  let p := search source.step escaping fuel 0 (load (bits k))
  change Correct r k fuel (classify k p)
  change p.1 = 0+j at he
  rw [Nat.zero_add] at he
  change runFor source.step j (load (bits k)) = some p.2 at hr
  change escaping p.2 = true ∨ source.step p.2 = none ∨ j = fuel at ht
  rw [classify, he]
  split
  · rename_i hu
    refine ⟨hj, ⟨_, hr, hu⟩, ?_⟩
    intro hm
    have hn : Halts machine.step (Binary.input L (input k)) := (Variant.equivalent h _).mp hm
    have hw := load_word (bits k)
    rw [number_bits] at hw
    rw [← hw, Result.Repeat.halts_iff, Halts, reaches_eval (reaches_of_runFor hr)] at hn
    exact escaping_diverges hu hn
  · rename_i hu
    cases hs : source.step p.2 with
    | none =>
      have hg := final_measures h hr hs
      rw [number_bits] at hg
      exact ⟨hj, ⟨_, hr, hs⟩, hg⟩
    | some d =>
      have hf : j = fuel := (ht.resolve_left hu).resolve_left (by rw [hs]; exact Option.some_ne_none _)
      rw [hf] at hr
      have hd : runFor source.step (fuel+1) (load (bits k)) = some d := by
        rw [runFor_add, hr, Option.bind_some, runFor, hs]; rfl
      have hv := source_trace h (bits k) (fuel+1)
      rw [number_bits, hd] at hv
      have hp := present hv
      exact ⟨⟨_, hd⟩, hp⟩

theorem wrapped_output {xs : List Bool} {fuel t g e : ℕ}
    (h : run (Result.Repeat.count xs) fuel = .halts t g e) :
    Result.compute id xs = Part.some (read g) := by
  have hc := run_correct (r := C) (.inl rfl) (Result.Repeat.count xs) fuel
  rw [h, Correct] at hc
  obtain ⟨c, hm, rfl⟩ := hc.2.2.output
  rw [variant_C] at hm
  rw [← self_simulation, Result.compute, Part.eq_some_iff.mpr hm]
  rfl

theorem wrapped_diverges {xs : List Bool} {fuel t : ℕ}
    (h : run (Result.Repeat.count xs) fuel = .diverges t) :
    ¬Halts machine.step (Binary.input L xs) := by
  have hc := run_correct (r := C) (.inl rfl) (Result.Repeat.count xs) fuel
  rw [h, Correct, variant_C] at hc
  exact mt (halts xs).mpr hc.2.2

end UTMs.Binary14.Fixed

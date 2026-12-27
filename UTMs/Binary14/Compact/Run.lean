module

public import UTMs.Binary14.Compact.Measure
public import UTMs.Binary14.Result.Run

/-!
# Bounded runs on the compact input

A source step gives an exact schedule of D0 events. The bounded
runner can certify a pending observation or the full measurements
on both the abstract input word and its byte-aligned image.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open State StateTransition Bounded
open Result (Entry Entries Ready initial initial_ready size_bound answer Verdict)

def ticks (s j : ℕ) := 27*s*(8^j-1)

theorem ticks_succ (s j : ℕ) : ticks s (j+1) = 189*s + ticks (8*s) j := by
  have hp : 0 < 8^j := Nat.pow_pos (by decide)
  have he : 8^(j+1)-1 = 7 + 8*(8^j-1) := by rw [Nat.pow_succ]; omega
  rw [ticks, ticks, he, Nat.mul_add, ← Nat.mul_assoc (27*s) 8,
    show 27*s*7 = 189*s by omega, show 27*s*8 = 27*(8*s) by omega]

theorem ticks_pos {s j : ℕ} (hs : 0 < s) (hj : 0 < j) : 0 < ticks s j := by
  cases j with
  | zero => omega
  | succ j => rw [ticks_succ]; omega

variable {α : Type} [DecidableEq α] (T : Binary.Machine α)

def events (s j : ℕ) := ticks s j * 2^(target T).depth

theorem running_ticks {c d : Binary.Config α} {es : Entries α} {j : ℕ}
    (hs : Ready c es) (hr : runFor T.step j c = some d) :
    ∃ ys, Ready d ys ∧ ys.length = es.length*8^j ∧
      runFor (target T).tick (ticks es.length j) (state c.tape.read es) =
        some (state d.tape.read ys) := by
  induction j generalizing c es with
  | zero => cases hr; exact ⟨es, hs, by simp, by simp [ticks, runFor]⟩
  | succ j ih =>
    rw [runFor] at hr
    obtain ⟨e, he, hx⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨ms, hu, hl, h₁⟩ := step_row T hs he
    obtain ⟨ys, hy, hv, h₂⟩ := ih hu hx
    refine ⟨ys, hy, ?_, ?_⟩
    · rw [hv, hl, Nat.pow_succ]; ac_rfl
    · rw [ticks_succ, ← hl, runFor_add, h₁, Option.bind_some, h₂]

variable (c : Binary.Config α)

def done (t y : ℕ) :=
  let s := letters c
  let k := packetSteps s t y
  let z := exponent T.states.length
  Verdict.halts t (gapSize z s k) (totalD z k) y

def run (fuel : ℕ) :=
  let p := search T.step (fun _ => false) fuel 0 c
  if (T.step p.2).isSome then Verdict.running else done T c p.1 (answer p.2)

def Correct (r : State) (fuel : ℕ) : Verdict → Prop
  | .halts t g e y => t ≤ fuel ∧
      (∃ d, runFor T.step t c = some d ∧ T.step d = none ∧ answer d = y) ∧
      Observe.Measured r (inputWord T c) g e ∧ Observe.Measured r (fileWord T c) g e ∧
      readGap g = y
  | .running => (∃ d, runFor T.step (fuel+1) c = some d) ∧
      ∃ z, z ∈ Watch.monitor (variant r).step (events T (letters c) (fuel+1))
        (Binary.input L (inputWord T c))

variable {r : State} (h : r = C ∨ r = L ∨ r = M)
include h

theorem done_correct {t fuel : ℕ} {d : Binary.Config α} (ht : t ≤ fuel)
    (hr : runFor T.step t c = some d) (hd : T.step d = none) :
    Correct T c r fuel (done T c t (answer d)) := by
  have hm := measures h hr hd
  refine ⟨ht, ⟨d,hr,hd,rfl⟩, hm, file_measures h hr hd, ?_⟩
  obtain ⟨z, hz, hg⟩ := hm.output
  have hs : d ∈ eval T.step c := mem_eval.mpr ⟨reaches_of_runFor hr, hd⟩
  have hv := variants T c h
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
    refine ⟨⟨_,hu⟩,?_⟩
    obtain ⟨_,_,_,hk⟩ := running_ticks T (initial_ready c) hu
    have hp := ticks_pos (s := (initial c).length) (by have := size_bound (initial_ready c); omega)
      (Nat.succ_pos fuel)
    rw [Variant.monitor_input h, letters_ok, events, inputWord, Rules.first_event _ _ _
      (Nat.mul_pos hp (Nat.two_pow_pos _))]
    have hs' := (target T).timed (bias (2^(target T).scale) (initial c).length)
      (state c.tape.read (initial c)) (phase_lt _)
    obtain ⟨_,_,_,z,hz,_⟩ := hs'.span_many hp hk
    exact ⟨z,hz⟩

end UTMs.Binary14.Compact

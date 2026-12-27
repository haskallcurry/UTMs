module

public import UTMs.Binary14.Fixed.Gap
public import UTMs.Binary14.Observe.Explicit

/-!
# Observing the inner fourteen-state machine

Drop the preamble steps and undo the reflection. The observer uses
only the physical tape and the same fixed state enumeration for every
inner program. The formula for the event count works for every k.
-/

@[expose] public section

namespace UTMs.Binary14.Fixed

open State Watch Observe Result
open Repetition (embed)

theorem padded_trace (xs : List Bool) (n j : ℕ) :
    (Part.ofOption (runFor step j ⟨L, Tape.atRight false (List.replicate n false) xs⟩)).map
        (fun d => some (view d)) =
      (Part.ofOption (runFor step j (Binary.input L xs))).map (fun d => some (view d)) := by
  let c : Config := ⟨L, Tape.atRight false (List.replicate n false) xs⟩
  have he : Repeat.entries c = Repeat.entries (Binary.input L xs) := by
    simp only [c, Repeat.entries, Binary.middle, Binary.cells, Binary.input, Tape.atRight,
      number_zeros, Binary.number]
  rw [← counted (M := machine) (Repeat.ready c) 0,
    ← counted (M := machine) (Repeat.ready (Binary.input L xs)) 0, he]
  rfl

theorem embedded (j : ℕ) (c : Config) :
    runFor (Repeat.strip machine L).step j (embed c) = (runFor step j c).map embed := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
    rw [runFor, runFor, Repeat.embed_step, step]
    cases machine.step c with
    | none => rfl
    | some d => exact ih d

def reorient : Option (View Q) → Option (View State)
  | some (some q, l, b, r) => some (q, r, b, l)
  | _ => none

def inspect (t : Tape Bool) := reorient (Observe.read source false (false :: t.right))

def events (k j : ℕ) := 496*(k+2)*(8^j-1)*2^106

theorem events_eq (k j : ℕ) : events k j = Observe.events source (k+2) j := by
  rw [Observe.events, cost]; rfl

variable {r : State} (hr : r = C ∨ r = L ∨ r = M)
include hr in
theorem source_trace (xs : List Bool) (j : ℕ) :
    (monitor (variant r).step (events (Binary.number xs) j)
        (Binary.input L (input (Binary.number xs)))).map (fun x => sample source j x.tape) =
      (Part.ofOption (runFor source.step j (load xs))).map (fun d => some (view d)) := by
  rw [events_eq, Variant.monitor_input hr, ← load_word, ← row_size]
  exact counted (M := source) (Repeat.ready _) 0 j

theorem raw_run (xs : List Bool) (a j : ℕ) :
    runFor source.step (a+2+j) (load (List.replicate a true ++ false :: xs)) =
      (runFor step j ⟨L, Tape.atRight false (List.replicate (a+2) false) xs⟩).map
        (reflect ∘ embed) := by
  have hs := Repeat.clear machine L xs (a+1) 0
  rw [Nat.zero_add, List.replicate_zero, List.replicate_succ (n := a), List.cons_append, Nat.add_assoc] at hs
  rw [source, show load (List.replicate a true ++ false :: xs) =
      reflect (⟨none, Tape.atRight false [] (true :: (List.replicate a true ++ false :: xs))⟩ :
        Binary.Config Q) from rfl, reflect_run, runFor_add, hs, Option.bind_some, embedded,
    Option.map_map]

include hr in
theorem trace_factor (xs : List Bool) (a k j : ℕ)
    (hk : k+1 = 2^a * (2 * Binary.number xs + 1)) :
    (monitor (variant r).step (events k (a+2+j)) (Binary.input L (input k))).map
        (fun x => inspect x.tape) =
      (Part.ofOption (runFor step j (Binary.input L xs))).map (fun d => some (view d)) := by
  have he : k = Binary.number (List.replicate a true ++ false :: xs) :=
    Nat.succ.inj (hk.trans (stack_size xs a).symm)
  have ht := congrArg (Part.map reorient) (source_trace hr
    (List.replicate a true ++ false :: xs) (a+2+j))
  rw [Part.map_map, raw_run, Part.map_map, ← he] at ht
  have hi : reorient ∘ (fun x : Config => sample source (a+2+j) x.tape) =
      fun x => inspect x.tape := by
    funext x
    rw [Function.comp_apply, inspect, sample_form, ite_eq_right (by omega : a+2+j ≠ 0)]
  rw [hi] at ht
  rw [ht, ← padded_trace xs (a+2)]
  cases runFor step j _ with
  | none => exact (Part.map_none _).trans (Part.map_none _).symm
  | some _ => rfl

include hr in
/-- Every copy count has a complete readable inner computation. -/
theorem trace (k j : ℕ) :
    (monitor (variant r).step (events k (ones k+2+j)) (Binary.input L (input k))).map
        (fun x => inspect x.tape) =
      (Part.ofOption (runFor step j (Binary.input L (inner k)))).map
        (fun d => some (view d)) :=
  trace_factor hr _ _ _ _ (factor k)

end UTMs.Binary14.Fixed

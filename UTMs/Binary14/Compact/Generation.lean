module

public import UTMs.Binary14.Compact.Pass

/-!
# Twenty-seven packet operations per letter

The first two passes together take nine steps. The other three take
five, six and seven. The last pass emits both children and propagates
the phase bit to the next letter.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List
open Result (Entry letters spawn length_letters)
open Counter (uniform_length)

variable {α : Type}

def row (es : List (Entry α)) := es.flatMap first

theorem cost (es : List (Entry α)) : (row es).length + (es.flatMap second).length = 9*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have h : (first e).length + (second e).length = 9 := by
      unfold first second; split <;> rfl
    rw [row, flatMap_cons, flatMap_cons, ← row, length_append, length_append, length_cons]
    omega

variable (G : Genera.Grammar α) (mark : α → Bool) [DecidableEq α]

theorem start_passes (es : List (Entry α)) (p : Bool) (hx : G.stop ∉ letters es) :
    pass (rules G mark) (phase p) (row es) = (phase p, es.flatMap second) ∧
    pass (rules G mark) (phase p) (es.flatMap second) =
      (phase p, (letters es).flatMap third) := by
  induction es with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    change G.stop ∉ e.letter :: letters es at hx
    rw [mem_cons, not_or] at hx
    obtain ⟨ha,hb⟩ := ih hx.2
    exact ⟨pass_append (pass_first G mark e p (Ne.symm hx.1)) ha,
      pass_append (pass_second G mark e p) hb⟩

theorem next_passes (xs : List α) (p : Bool) :
    pass (rules G mark) (phase p) (xs.flatMap third) = (phase p, xs.flatMap fourth) ∧
    pass (rules G mark) (phase p) (xs.flatMap fourth) = (phase p, xs.flatMap fifth) ∧
    pass (rules G mark) (phase p) (xs.flatMap fifth) =
      (phase (Genera.advance G p xs), row (spawn G mark p xs)) := by
  induction xs generalizing p with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs ih =>
    refine ⟨pass_append (pass_third G mark x p) (ih p).1,
      pass_append (pass_fourth G mark x p) (ih p).2.1, ?_⟩
    have h := pass_append (pass_fifth G mark x p) (ih (p ^^ G.width x)).2.2
    rw [append_assoc] at h
    exact h

theorem generation (es : List (Entry α)) (p : Bool) (hx : G.stop ∉ letters es) :
    runFor (rules G mark).tick (27*es.length) ⟨phase p, row es⟩ =
      some ⟨phase (Genera.advance G p (letters es)), row (spawn G mark p (letters es))⟩ := by
  obtain ⟨h₁,h₂⟩ := start_passes G mark es p hx
  obtain ⟨h₃,h₄,h₅⟩ := next_passes G mark (letters es) p
  have hc : 27*es.length = (row es).length + (es.flatMap second).length +
      ((letters es).flatMap third).length + ((letters es).flatMap fourth).length +
      ((letters es).flatMap fifth).length := by
    rw [cost, uniform_length (m := 5) (f := third) (fun _ => rfl),
      uniform_length (m := 6) (f := fourth) (fun _ => rfl),
      uniform_length (m := 7) (f := fifth) (fun _ => rfl), length_letters]
    omega
  rw [hc, runFor_add, runFor_add, runFor_add, runFor_add,
    pass_turn h₁, Option.bind_some, pass_turn h₂, Option.bind_some,
    pass_turn h₃, Option.bind_some, pass_turn h₄, Option.bind_some, pass_turn h₅]

end UTMs.Binary14.Compact

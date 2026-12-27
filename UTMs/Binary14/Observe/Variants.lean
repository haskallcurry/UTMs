module

public import UTMs.Binary14.Observe.Counts
public import UTMs.Binary14.Observe.Effective

/-!
# Counting D0 events in the three variants

The only transient state disagreement occurs on a known one. It
therefore cannot change which transitions count as D0 or the physical
configuration immediately after a counted transition.
-/

@[expose] public section

namespace UTMs.Binary14.Variant

open State StateTransition Watch

variable {r : State} (hr : r = C ∨ r = L ∨ r = M)
include hr

theorem paused_sync {a b : Config} (h : Aligned r a b) :
    Option.Rel (Aligned r) (quiet a) (pause (variant r).step b) := by
  have he := sync hr h
  cases h with
  | same q t _ =>
    by_cases h : q = D ∧ t.read = false
    · simp only [quiet, pause, h]
      exact .none
    · simpa only [quiet, pause, h, ↓reduceIte] using he
  | returning _ _ =>
    simpa only [quiet, pause, show C ≠ D by decide, show r ≠ D from by
      rcases hr with rfl | rfl | rfl <;> decide, false_and, ↓reduceIte] using he

theorem paused_respects : Respects quiet (pause (variant r).step) (Aligned r) := by
  intro a b h
  have he := paused_sync hr h
  generalize quiet a = x at he ⊢
  generalize hb : pause (variant r).step b = y at he ⊢
  cases he with
  | none => rfl
  | some hu =>
    exact ⟨_, hu, .single hb⟩

omit hr in
theorem at_pause {x y : Config} (h : Aligned r x y) (hx : quiet x = none) :
    step x = (variant r).step y ∧ ∀ z ∈ step x, Aligned r z z := by
  cases h with
  | returning t ht =>
    change quiet ⟨C, t⟩ = none at hx
    simp [quiet, pause, step, Binary.Machine.step, Binary.Machine.fetch, machine, ht, table, left] at hx
  | same q t _ =>
    by_cases h : q = D ∧ t.read = false
    · obtain ⟨rfl, hb⟩ := h
      cases t with
      | mk l b u =>
        change b = false at hb
        subst b
        refine ⟨rfl, ?_⟩
        intro z hz
        cases hz
        exact .same _ _ (by intro _; rfl)
    · rw [quiet, pause, ite_eq_right h] at hx
      have hh := (halting_instruction _).mp hx
      change q = C ∧ t.read = false at hh
      rw [hh.1]
      refine ⟨rfl, ?_⟩
      rw [hh.1] at hx
      rw [hx]
      intro z hz; cases hz

theorem monitor_eq {a : Config} (h : Aligned r a a) (n : ℕ) :
    watch n a = monitor (variant r).step n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [watch_succ, monitor, next, nextFor, nextFor]
    by_cases ha : (eval quiet a).Dom
    · obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp ha
      obtain ⟨y, he, hy⟩ := tr_eval (paused_respects hr) h hx
      obtain ⟨hf, hu⟩ := at_pause he (mem_eval.mp hx).2
      rw [Part.eq_some_iff.mpr hx, Part.eq_some_iff.mpr hy,
        Part.bind_some, Part.bind_some, ← hf]
      cases he' : step x with
      | none => exact (Part.bind_none _).trans (Part.bind_none _).symm
      | some z =>
        change (Part.some z).bind _ = (Part.some z).bind _
        rw [Part.bind_some, Part.bind_some]
        exact ih (hu z he')
    · have h' := mt (tr_eval_dom (paused_respects hr) h).mp ha
      rw [Part.eq_none_iff'.mpr ha, Part.eq_none_iff'.mpr h', Part.bind_none, Part.bind_none,
        Part.bind_none, Part.bind_none]

theorem monitor_input (w : List Bool) (n : ℕ) :
    monitor (variant r).step n (Binary.input L w) = watch n (Binary.input L w) :=
  (monitor_eq hr (.same _ _ (by intro h; cases h)) n).symm

end UTMs.Binary14.Variant

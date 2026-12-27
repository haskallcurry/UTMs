module

public import UTMs.Binary14.Routes.Universal

/-!
# Comparing individual observations on the twelve routes

The common return cannot hide any D0 events. The right-hand word at
each event agrees up to trailing blank cells, even on arbitrary inputs
and runs with infinitely many events.
-/

@[expose] public section

namespace UTMs.Binary14.Route

open List State StateTransition Watch
open Compact.Padding (More extra)

theorem no_event {f : Config → Option Config} {m i j : ℕ} {u v : Config}
    (h : runFor (logged f) m (u,i) = some (v,j)) :
    i ≤ j ∧ (i = j → runFor (pause f) m u = some v) := by
  induction m generalizing u i with
  | zero => cases h; exact ⟨le_rfl,fun _ => rfl⟩
  | succ m ih =>
    rw [runFor,logged] at h
    cases hs : f u with
    | none => rw [hs] at h; cases h
    | some x =>
      rw [hs] at h
      by_cases he : Event u
      · rw [ite_eq_left he] at h
        have := (ih (u := x) (i := i+1) h).1
        exact ⟨by omega,by omega⟩
      · rw [ite_eq_right he] at h
        obtain ⟨hl,hh⟩ := ih (u := x) (i := i) h
        refine ⟨hl,fun hi => ?_⟩
        unfold Event at he
        rw [runFor,pause,ite_eq_right he,hs,Option.bind_some,hh hi]

variable {p : Route} {x y : Config}

theorem Aligned.event (h : p.Aligned x y) : Event y ↔ Event x := by
  obtain ⟨_,i,rfl⟩ := h
  by_cases hc : x.state = C
  · simp [image,hc,extra,Event]
  · simp [image,hc,extra,Event]

theorem pause_eq (f : Config → Option Config) (s : Config) :
    pause f s = if Event s then none else f s := rfl

theorem paused_respects (p : Route) :
    Respects (pause core) (pause p.tm.step) p.Aligned := by
  intro x y h
  rw [pause_eq]
  by_cases he : Event x
  · rw [ite_eq_left he,pause_eq,ite_eq_left (h.event.mpr he)]
  · rw [ite_eq_right he]
    cases hs : core x with
    | none => rw [pause_eq,(stop h hs).1]; simp
    | some u =>
      obtain ⟨v,hv,hr⟩ := advance h hs 0
      rw [ite_eq_right he] at hr
      exact ⟨v,hv,progress (positive p x) ((no_event hr).2 rfl)⟩

theorem synchronized (h : p.Aligned x y) (hx : pause core x = none) :
    Option.Rel p.Aligned (core x) (p.tm.step y) := by
  cases hs : core x with
  | none => rw [(stop h hs).1]; exact .none
  | some u =>
    have he : Event x := by
      by_contra hn
      rw [pause_eq,ite_eq_right hn,hs] at hx
      cases hx
    have hc : p.cost x = 1 := by simp [cost,he.1]
    obtain ⟨v,hv,hr⟩ := advance h hs 0
    have hh := plain hr
    rw [hc,runFor] at hh
    simp [runFor] at hh
    rw [hh]
    exact .some hv

variable {β : Type} (read : List Bool → β)
  (hr : ∀ w n, read (w ++ replicate n false) = read w)
include hr

theorem monitor_core (h : p.Aligned x y) (n : ℕ) :
    (monitor p.tm.step n y).map (fun c => read c.tape.right) =
      (monitor core n x).map (fun c => read c.tape.right) := by
  induction n generalizing x y with
  | zero =>
    obtain ⟨_,i,rfl⟩ := h
    rw [monitor,monitor,Part.map_some,Part.map_some]
    simp only [extra,hr]
    unfold image
    split <;> rfl
  | succ n ih =>
    rw [monitor,monitor,nextFor,nextFor]
    by_cases hd : (eval (pause core) x).Dom
    · obtain ⟨u,hu⟩ := Part.dom_iff_mem.mp hd
      obtain ⟨v,huv,hv⟩ := tr_eval (paused_respects p) h hu
      have hh := synchronized huv (mem_eval.mp hu).2
      rw [Part.eq_some_iff.mpr hu,Part.eq_some_iff.mpr hv,Part.bind_some,Part.bind_some]
      generalize core u = g at hh ⊢
      generalize p.tm.step v = f at hh ⊢
      cases hh with
      | none => simp
      | some he => simpa using ih he
    · have h' := mt (tr_eval_dom (paused_respects p) h).mp hd
      rw [Part.eq_none_iff'.mpr hd,Part.eq_none_iff'.mpr h',Part.bind_none,Part.bind_none,
        Part.bind_none,Part.bind_none]

theorem same_monitor (p : Route) (n : ℕ) (t : Tape Bool) :
    (monitor p.tm.step n ⟨L,t⟩).map (fun c => read c.tape.right) =
      (watch n ⟨L,t⟩).map (fun c => read c.tape.right) := by
  have he := monitor_core read hr (init (.ll .viaC) t) n
  rw [original] at he
  exact (monitor_core read hr (init p t) n).trans he.symm

end UTMs.Binary14.Route

module

public import UTMs.Binary14.Result.Source

/-!
# Reading the right stack

The last broadcast gives one mark for each letter of the right stack.
It has width zero throughout. The final row consists of a stop at the
front followed by dummy letters, each with a short block.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open List Binary Binary.Letter Binary.Kind

variable {Q : Type} (M : Binary.Machine Q)

theorem marked_spawn (p : Bool) (xs : List (Letter Q)) :
    marks (spawn (grammar M) mark p xs) = (xs.filter mark).length := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [spawn, marks_cons, marks_cons, ih, filter_cons]
    simp only [leftChild, rightChild, Bool.toNat_false, Nat.zero_add]
    cases mark x <;> simp [Nat.add_comm]

theorem marked_right (c : Binary.Config Q) :
    ((middle c).filter mark).length = number c.tape.right := by
  simp [middle, Binary.cells, filter_replicate, mark]

variable {c : Binary.Config Q} {es : Entries Q}

theorem count_marks (p : Bool) (hs : Ready c es) :
    marks (next M p es) = number c.tape.right := by
  have he : (clean (letters es)).filter mark = (letters es).filter mark := by
    rw [clean, filter_filter]
    apply filter_congr
    intro x _
    cases x <;> simp [real, mark]
  rw [next, marked_spawn, ← he, hs.clean_eq, marked_right]

theorem short_spawn (p : Bool) {xs : List (Letter Q)}
    (hw : ∀ x ∈ xs, (grammar M).width x = false) :
    Short (spawn (grammar M) mark p xs) := by
  induction xs generalizing p with
  | nil => exact fun _ hx => (not_mem_nil hx).elim
  | cons x xs ih =>
    intro e he
    rw [spawn, mem_cons, mem_cons] at he
    rcases he with rfl | rfl | he
    · rfl
    · simp [rightChild, hw x mem_cons_self]
    · exact ih _ (fun y hy => hw y (mem_cons_of_mem _ hy)) e he

theorem short_next (p : Bool) (hs : Ready c es) : Short (next M p es) := by
  apply short_spawn
  intro x hx
  by_cases h : real x = true
  · have hm : x ∈ middle c := hs.clean_eq ▸ mem_filter.mpr ⟨hx, h⟩
    simp only [middle, Binary.cells, mem_append, mem_singleton, mem_replicate] at hm
    rcases hm with ((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) | rfl <;> rfl
  · rw [not_real h]; rfl

variable [DecidableEq Q]

theorem simulate_stop (hs : Ready c es) (hh : M.fetch c = none) :
    runFor (target M).tick (1216*es.length + answer c) (state c.tape.read es) =
      some ⟨17, []⟩ := by
  have hp := second_stop M c hh
  have h₁ := advance M hs hp (middle_no_stop c)
  have hc : ((grammar M).children c.tape.read (broadcast c.state header)).1 = stop := by
    unfold Binary.Machine.fetch at hh
    simp [grammar, children, output, hh]
  have hs' := (produce M hs hp hc).clean_eq
  have ht := short_next M c.tape.read hs
  have hm := count_marks M c.tape.read hs
  have hl := next_length M c.tape.read es
  obtain ⟨e, ys, he, hem⟩ : ∃ e ys, next M c.tape.read es = e :: ys ∧
      e.letter = stop ∧ e.marked = false := by
    obtain ⟨u, hu⟩ := hs.first
    rw [next, hu, spawn]
    exact ⟨_, _, rfl, hc, rfl⟩
  rw [he] at h₁ hs' ht hm hl
  have hn : stop ∉ letters ys := by
    change clean (e.letter :: letters ys) = _ at hs'
    rw [hem.1, clean_cons, ite_eq_left (show real (stop : Letter Q) = true from rfl), cons.injEq] at hs'
    intro h
    have hu : stop ∈ clean (letters ys) := mem_filter.mpr ⟨h, rfl⟩
    rw [hs'.2] at hu
    exact not_mem_nil hu
  have h₂ := terminate (grammar M) mark c.tape.read ht hem.1 hem.2 hn
  rw [hl, hm] at h₂
  rw [show 1216*es.length + answer c =
      496*es.length + (360*(2*es.length) + (2*number c.tape.right + c.tape.read.toNat))
      by rw [answer, number]; omega, runFor_add, h₁, Option.bind_some]
  exact h₂

end UTMs.Binary14.Result

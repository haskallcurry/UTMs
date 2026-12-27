module

public import UTMs.FourFive.Queue

/-!
# An empty dequeue and its numerical result

The head finishes in C on a blank. One blank separates it from a run
of threes containing the old gate and every cell of the gap. The
program, if present, consists entirely of low digits at this point.
-/

@[expose] public section

namespace UTMs.FourFive

open State Sym List StateTransition

def marker (z : Sym) : Bool := decide (z = high false)

def measure (t : Tape Sym) := (t.left.tail.takeWhile marker).length

def span (g : ℕ) (w : Bits) := g+2+w.length

def endState (l : List Sym) (n : ℕ) :=
  fwd C (blank :: (replicate n (high false) ++ l)) []

theorem sweep_end (n : ℕ) (l : List Sym) :
    Reaches step (fwd D l (replicate n (low false) ++ [high false]))
      (endState l (n+1)) := by
  induction n generalizing l with
  | zero => exact .head rfl (.single rfl)
  | succ n ih =>
    rw [replicate_succ, cons_append]
    refine .head rfl ?_
    have h := ih (high false :: l)
    rwa [endState, ← singleton_append, ← append_assoc, ← replicate_succ'] at h

theorem reach_end (g : ℕ) (l : List Sym) :
    Reaches step (fwd C l (line g false [])) (endState l (g+2)) := by
  rw [line, replicate_succ, map_nil, cons_append]
  refine .head rfl ?_
  have h := sweep_end g (high false :: l)
  rwa [endState, ← singleton_append, ← append_assoc, ← replicate_succ'] at h

theorem measure_end (d g : ℕ) (p : Bits) :
    measure (endState (saved d p) g).tape = g := by
  change (takeWhile marker (replicate g (high false) ++ saved d p)).length = g
  induction g with
  | zero =>
    rw [replicate_zero, nil_append, saved, ← map_reverse]
    cases (register d p).reverse <;> rfl
  | succ g ih =>
    rw [replicate_succ, cons_append, takeWhile_cons_of_pos (by rfl), length_cons, ih]

theorem empty {d g : ℕ} {u : Bits} (h : (true :: u).length = 2^d) :
    ∃ z ∈ eval step (rest d (true :: u) g false []), measure z.tape = span g [] := by
  have hr := (command h (can_read h) (line g false [])).2
  exact ⟨_, mem_eval.mpr ⟨hr.to_reflTransGen.trans (reach_end _ _),rfl⟩, measure_end _ _ _⟩

end UTMs.FourFive

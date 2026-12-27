module

public import UTMs.Genera.Alignment

/-!
# Simulation of one generation

The forward pass reads all parents and writes pairs of reverse blocks.
Ordinary pairs turn back into forward blocks without moving the phase.
If exactly one child is the stop symbol, its reverse block changes the
alignment of both the unread suffix and the already generated prefix.
-/

@[expose] public section

namespace UTMs.Genera.Grammar

open List Grill StateTransition

variable {α : Type} [DecidableEq α] (G : Grammar α)

/-- A generation at the moment when its first parent is about to be read. -/
def start (p : Bool) (xs : List α) := G.config (G.base p) (G.forward xs)

theorem forward_pass (p : Bool) (xs : List α) (hx : G.stop ∉ xs) :
    G.Converts (G.base p) (G.forward xs) (G.reverseBlocks (sided (pairs G p xs)))
      (G.base (advance G p xs)) := by
  induction xs generalizing p with
  | nil => exact .nil
  | cons y ys ih =>
    simp only [mem_cons, not_or] at hx
    have h := (G.E_converts p (Ne.symm hx.1)).append (ih (p ^^ G.width y) hx.2)
    simpa only [forward, reverseBlocks, pairs, sided, flatMap_cons, flatMap_nil,
      append_nil, cons_append, nil_append, append_assoc, advance] using h

theorem reverse_pass (p : Bool) (ps : List (α × α)) (hp : G.stop ∉ flattenPairs ps) :
    G.Converts (G.base p) (G.reverseBlocks (sided ps)) (G.forward (flattenPairs ps))
      (G.base p) := by
  induction ps with
  | nil => exact .nil
  | cons pair ps ih =>
    change G.stop ∉ pair.1 :: pair.2 :: flattenPairs ps at hp
    simp only [mem_cons, not_or] at hp
    have h := (G.D_converts p false (Ne.symm hp.1)).append
      (G.D_converts (!p) true (Ne.symm hp.2.1))
    rw [Bool.not_not] at h
    simpa only [reverseBlocks, sided, forward, flattenPairs, flatMap_cons, append_assoc,
      cons_append, nil_append] using h.append (ih hp.2.2)

/-- A nonempty generation without a stop in either generation makes progress. -/
theorem generation (p : Bool) (xs : List α) (hne : xs ≠ []) (hx : G.stop ∉ xs)
    (hy : G.stop ∉ next G p xs) :
    Reaches₁ Grill.step (G.start p xs) (G.start (advance G p xs) (next G p xs)) :=
  ((G.forward_pass p xs hx).process_all₁ (G.forward_ne_nil hne)).trans_left
    (G.reverse_pass _ _ hy).process_all

/-- While displaced, ordinary parents produce zeros and keep the displacement. -/
theorem shifted_parents (p : Bool) (xs : List α) (hx : G.stop ∉ xs) :
    ∃ n, G.Converts (G.base p + 3*G.a) (G.forward xs) (zeros n)
      (G.base (advance G p xs) + 3*G.a) := by
  induction xs generalizing p with
  | nil => exact ⟨0, .nil⟩
  | cons y ys ih =>
    simp only [mem_cons, not_or] at hx
    obtain ⟨n, he⟩ := G.emit_E_shifted p y
    have h : G.Converts (G.base p + 3*G.a) (G.E y) (zeros n)
        (G.base (p ^^ G.width y) + 3*G.a) :=
      ⟨he, G.E_alignment _ _ (Ne.symm hx.1)⟩
    obtain ⟨m, hm⟩ := ih (p ^^ G.width y) hx.2
    exact ⟨n+m, by rw [← zeros_append]; exact h.append hm⟩

theorem shifted_children (p : Bool) (ys : List (Bool × α)) (hy : G.stop ∉ ys.map Prod.snd) :
    ∃ q n, G.Converts (G.base p + 3*G.a) (G.reverseBlocks ys) (zeros n)
      (G.base q + 3*G.a) := by
  induction ys generalizing p with
  | nil => exact ⟨p, 0, .nil⟩
  | cons pair ys ih =>
    simp only [map_cons, mem_cons, not_or] at hy
    obtain ⟨n, he⟩ := G.emit_D_shifted p pair.1 pair.2
    have h : G.Converts (G.base p + 3*G.a) (G.D pair.1 pair.2) (zeros n)
        (G.base (!p) + 3*G.a) :=
      ⟨he, G.D_alignment _ _ _ (Ne.symm hy.1)⟩
    obtain ⟨q, m, hm⟩ := ih (!p) hy.2
    exact ⟨q, n+m, by rw [← zeros_append]; exact h.append hm⟩

/-- Having read the stop child, drain the remaining children and all the
parents already written. The stop parent is last, so its ending phase is free. -/
theorem drain (p : Bool) (ys : List (Bool × α)) (xs : List α)
    (hy : G.stop ∉ ys.map Prod.snd) (hx : G.stop ∉ xs) :
    Halts Grill.step (G.config (G.base p + 3*G.a)
      ((G.reverseBlocks ys ++ G.forward xs) ++ G.E G.stop)) := by
  obtain ⟨q, n, hn⟩ := G.shifted_children p ys hy
  obtain ⟨m, hm⟩ := G.shifted_parents q xs hx
  refine halts_of_reaches ((hn.append hm).process _) ?_
  obtain ⟨k, hk⟩ := G.emit_E_shifted (advance G q xs) G.stop
  refine halts_of_reaches (G.realizes.process _ (G.E G.stop) _) ?_
  rw [hk, zeros_append, zeros_append]
  exact halt_zeros _ _

/-- The suffix `xs` keeps track of parents written before the unique stop. -/
theorem halt_reverse (p : Bool) (ys : List (Bool × α)) (xs : List α)
    (hy : (ys.map Prod.snd).count G.stop = 1) (hx : G.stop ∉ xs) :
    Halts Grill.step (G.config (G.base p) (G.reverseBlocks ys ++ G.forward xs)) := by
  induction ys generalizing p xs with
  | nil => cases hy
  | cons pair ys ih =>
    rw [map_cons] at hy
    rw [reverseBlocks, flatMap_cons, append_assoc]
    obtain ⟨s, y⟩ := pair
    change count G.stop (y :: ys.map Prod.snd) = 1 at hy
    by_cases h : y = G.stop
    · subst y
      rw [count_cons_self] at hy
      exact halts_of_reaches ((G.stop_converts p s).process _)
        (G.drain (!p) ys xs (count_eq_zero.mp (by omega)) hx)
    · rw [count_cons_of_ne h] at hy
      refine halts_of_reaches ((G.D_converts p s h).process _) ?_
      have h' := ih (!p) (xs ++ [y]) hy (by simp [hx, Ne.symm h])
      simpa only [config, forward, reverseBlocks, flatMap_append, flatMap_cons,
        flatMap_nil, append_nil, append_assoc] using h'

/-- Exactly one stop child suffices to halt the compiled Grill Tag queue. -/
theorem generation_stop (p : Bool) (xs : List α) (hx : G.stop ∉ xs)
    (hy : (next G p xs).count G.stop = 1) :
    Halts Grill.step (G.start p xs) := by
  refine halts_of_reaches (G.forward_pass p xs hx).process_all ?_
  have h := G.halt_reverse (advance G p xs) (sided (pairs G p xs)) []
    (by rw [map_snd_sided]; exact hy) (by simp)
  simpa only [forward, flatMap_nil, append_nil] using h

end UTMs.Genera.Grammar

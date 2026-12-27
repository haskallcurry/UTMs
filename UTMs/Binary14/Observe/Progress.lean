module

public import UTMs.Binary14.Observe.Boundary
public import UTMs.Binary14.Observe.Entry

/-!
# A readable simulation with positive progress

Every source step increases the packet count. At a delimiter this is
visible as a strictly longer run of ones to the right. The first step
also works from the leftmost 1 of the compiled input.
-/

@[expose] public section

namespace UTMs.Binary14.Observe

open List State Result Counter StateTransition

section Timing

variable {α : Type} [DecidableEq α] {T : Table α}
    {n m : ℕ} {a b : Counter.Cfg α} {s t : Config}

theorem position (h : T.Timed n a s) :
    s.state = L ∧ s.tape.read = false ∧
    (pairs (Encoding.program T)).length + 1 ≤ s.tape.left.length ∧
    (s.tape.right.takeWhile id).length = T.cells*n + 2 := by
  obtain ⟨_, u, v, t, _, _, rfl⟩ := h
  refine ⟨rfl, rfl, ?_, gap_ones _ _⟩
  change (pairs (Encoding.program T)).length + 1 ≤
    ((pairs (replicate t false ++ Encoding.program T)).reverse ++ [false]).length
  rw [length_append, length_reverse, pairs_append, length_append]
  simp only [length_cons, length_nil]; omega

theorem different (hs : T.Timed n a s) (ht : T.Timed m b t) (hn : n < m) : s ≠ t := by
  have hp : 0 < T.cells :=
    Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by decide)) T.period_pos
  have hlt := Nat.mul_lt_mul_of_pos_left hn hp
  intro he
  have h₁ := (position hs).2.2.2
  rw [he, (position ht).2.2.2] at h₁
  omega

theorem from_start (ht : T.Timed m b t) (hq : a.pos < 18) (hn : n < m)
    (hr : Reaches step (Encoding.start T n a) t) :
    Reaches₁ step (Binary.input L (Encoding.word T n a)) t := by
  obtain ⟨hs, hz, hl, _⟩ := position ht
  have hu : Encoding.program T ≠ [] :=
    packed_ne_nil (Words.program_size T.program_cost)
  exact from_left _ _ hu hs hz hl (different (Encoding.timed T n a hq) ht hn) hr

end Timing

variable {Q : Type} [DecidableEq Q] {M : Binary.Machine Q}
    {c d : Binary.Config Q} {s : Config}

theorem Boundary.next (h : Boundary M c s) (hs : M.step c = some d) :
    ∃ t, Boundary M d t ∧ Reaches₁ step s t := by
  cases h with
  | @start es h₀ n =>
    obtain ⟨ys, hy, _, hr⟩ := simulate_one M h₀ hs
    have hu := Encoding.timed (target M) n (state c.tape.read es) (Expansion.phase_lt _)
    obtain ⟨t, ht, h₁⟩ := hu.advance_many hr
    have := size_bound h₀
    exact ⟨t, .work hy ht, from_start ht (Expansion.phase_lt _) (by omega) h₁⟩
  | work h₀ hu =>
    obtain ⟨ys, hy, _, hr⟩ := simulate_one M h₀ hs
    obtain ⟨t, ht, h₁⟩ := hu.advance_many hr
    have := size_bound h₀
    refine ⟨t, .work hy ht, ?_⟩
    exact Relation.reflTransGen_iff_eq_or_transGen.mp h₁ |>.resolve_left
      (different hu ht (by omega)).symm

theorem Boundary.halts_iff (h : Boundary M c s) :
    Halts step s ↔ Halts M.step c := by
  cases h with
  | @start es hs n =>
    have hu := Encoding.timed (target M) n (state c.tape.read es) (Expansion.phase_lt _)
    rw [Halts, Encoding.left_start]
    exact hu.halts_iff.trans ((packet_simulation M).halts_iff ⟨_, hs, rfl⟩)
  | work hs ht => exact ht.halts_iff.trans ((packet_simulation M).halts_iff ⟨_, hs, rfl⟩)

theorem simulates (M : Binary.Machine Q) : Simulates M.step step (Boundary M) where
  step h hs := h.next hs
  stop h hs := h.halts_iff.mpr (halts_now hs)

end UTMs.Binary14.Observe

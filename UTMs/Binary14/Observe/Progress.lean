module

public import UTMs.Binary14.Observe.Boundary

/-!
# A readable simulation with positive progress

Every source step increases the packet count. At a delimiter this is
visible as a strictly longer run of ones to the right. The first step
also works from the leftmost 1 of the compiled input.
-/

@[expose] public section

namespace UTMs.Binary14.Observe

open List State Result Counter StateTransition

/-- The two starts agree on every positive event count. -/
theorem first_event {α : Type} [DecidableEq α] (T : Table α) (m : ℕ) (a : Counter.Cfg α)
    {k : ℕ} (hk : 0 < k) :
    Watch.watch k (Binary.input L (Encoding.word T m a)) =
      Watch.watch k (Encoding.start T m a) := by
  let r := queue (T.cells*m + 2) (Encoding.payload T a)
  have hu : Encoding.program T ≠ [] :=
    packed_ne_nil (Words.program_size T.program_cost)
  have h₁ : Reaches Watch.quiet (Binary.input L (Encoding.word T m a))
      (back L [false] (pairs (Encoding.program T) ++ false :: r)) := by
    obtain ⟨_, _, he⟩ := exists_cons_of_ne_nil hu
    rw [Encoding.word, he]
    exact .single rfl
  have h₂ : Reaches Watch.quiet (Encoding.start T m a)
      (back L [false] (pairs (Encoding.program T) ++ false :: r)) :=
    (enter_program_quiet (Encoding.program T) [false] r hu).to_reflTransGen
  exact (Watch.advance h₁ hk).trans (Watch.advance h₂ hk).symm

variable {Q : Type} [DecidableEq Q] {M : Binary.Machine Q}
    {c d : Binary.Config Q} {s : Config}

theorem Boundary.next (h : Boundary M c s) (hs : M.step c = some d) :
    ∃ t, Boundary M d t ∧ Reaches₁ step s t := by
  cases h with
  | @start es h₀ n =>
    obtain ⟨ys, hy, _, hr⟩ := simulate_one M h₀ hs
    have hu := Encoding.timed (target M) n (state c.tape.read es) (Expansion.phase_lt _)
    have := size_bound h₀
    obtain ⟨t, ht, h₁⟩ := hu.span_many (by omega) hr
    refine ⟨t, .work hy ht, Watch.Span.forget (n := 3472*es.length * 2^Words.depth (target M).costExp)
      (u := suffix t) ?_⟩
    rw [Watch.Span, first_event _ _ _ h₁.1]
    exact h₁
  | work h₀ hu =>
    obtain ⟨ys, hy, _, hr⟩ := simulate_one M h₀ hs
    have := size_bound h₀
    obtain ⟨t, ht, h₁⟩ := hu.span_many (by omega) hr
    exact ⟨t, .work hy ht, h₁.forget⟩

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

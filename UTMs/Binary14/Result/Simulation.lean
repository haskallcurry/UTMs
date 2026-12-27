module

public import UTMs.Binary14.Result.SourceStop
public import UTMs.Binary14.Result.Clock

/-!
# Relating the source machine to the physical tape

A row of size S takes 496 S operations to double. Starting the counter
clock at 496 times the initial size maintains this exact multiple at
every generation boundary. A stop after the final doubling takes 360
operations per final letter plus the binary answer.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open StateTransition

theorem positive_run {α : Type} {f : α → Option α} {x y : α} {k : ℕ} (hk : 0 < k)
    (h : runFor f k x = some y) : Reaches₁ f x y := by
  cases k with
  | zero => omega
  | succ k =>
    rw [runFor] at h
    obtain ⟨z, hx, hy⟩ := Option.bind_eq_some_iff.mp h
    exact (show Reaches₁ f x z from .single hx).trans_left (reaches_of_runFor hy)

variable {Q : Type} (M : Binary.Machine Q)

theorem packet_simulation [DecidableEq Q] :
    Simulates M.step (target M).tick
      (fun c y => ∃ es, Ready c es ∧ y = state c.tape.read es) where
  step := by
    rintro c _ c' ⟨es, hs, rfl⟩ h
    obtain ⟨ys, hs', _, hr⟩ := simulate_one M hs h
    have := size_bound hs
    exact ⟨_, ⟨_, hs', rfl⟩, positive_run (by omega) hr⟩
  stop := by
    rintro c _ ⟨es, hs, rfl⟩ h
    have hr := simulate_stop M hs (Option.map_eq_none_iff.mp h)
    exact halts_of_reaches (reaches_of_runFor hr) (halts_now rfl)

variable [DecidableEq Q]

def Represents (c : Binary.Config Q) (s : Config) : Prop :=
  ∃ es d, Ready c es ∧ es.length = 2^d ∧
    (target M).Timed (496*es.length) (state c.tape.read es) s

variable {M} {c c' : Binary.Config Q} {s : Config}

theorem Represents.halts_iff (h : Represents M c s) :
    Halts machine.step s ↔ Halts M.step c := by
  obtain ⟨_, _, hs, _, ht⟩ := h
  exact ht.halts_iff.trans ((packet_simulation M).halts_iff ⟨_, hs, rfl⟩)

theorem Represents.next_step (h : Represents M c s) (hstep : M.step c = some c') :
    ∃ s', Represents M c' s' ∧ Reaches step s s' := by
  obtain ⟨es, d, hs, hl, ht⟩ := h
  obtain ⟨ys, hy, hy', hr⟩ := simulate_one M hs hstep
  obtain ⟨s', ht', hh⟩ := ht.advance_many hr
  rw [show 496*es.length + 3472*es.length = 496*ys.length by omega] at ht'
  refine ⟨s', ⟨ys, d+3, hy, ?_, ht'⟩, hh⟩
  rw [hy', hl, Nat.pow_add, Nat.mul_comm]

theorem Represents.run (h : Represents M c s) (hr : Reaches M.step c c') :
    ∃ s', Represents M c' s' ∧ Reaches step s s' := by
  induction hr with
  | refl => exact ⟨_, h, .refl⟩
  | tail _ hm ih =>
    obtain ⟨t, h₁, h₂⟩ := ih
    obtain ⟨u, h₃, h₄⟩ := h₁.next_step hm
    exact ⟨u, h₃, h₂.trans h₄⟩

theorem Represents.finish (h : Represents M c s) (hh : M.step c = none) :
    ∃ t ∈ eval step s, decode t.tape = answer c := by
  obtain ⟨es, d, hs, hl, ht⟩ := h
  obtain ⟨t, he, hc⟩ := ht.read_clock (simulate_stop M hs (Option.map_eq_none_iff.mp hh))
  refine ⟨t, he, decode_eq (d := d+1) ?_ ?_⟩
  · rw [Nat.pow_succ]; omega
  · have := size_bound hs
    rw [Nat.pow_succ, answer, Binary.number]
    have := Bool.toNat_le c.tape.read
    omega

theorem Represents.result (h : Represents M c s) (hc : c' ∈ eval M.step c) :
    ∃ t ∈ eval step s, decode t.tape = answer c' := by
  obtain ⟨hr, hh⟩ := mem_eval.mp hc
  obtain ⟨s', h', hs⟩ := h.run hr
  rw [reaches_eval hs]
  exact h'.finish hh

theorem Represents.correct (h : Represents M c s) :
    (eval machine.step s).map (fun t => decode t.tape) = (eval M.step c).map answer := by
  by_cases hh : Halts M.step c
  · obtain ⟨d, hd⟩ := Part.dom_iff_mem.mp hh
    obtain ⟨t, ht, he⟩ := h.result hd
    rw [Part.eq_some_iff.mpr hd, Part.eq_some_iff.mpr ht]
    exact congrArg Part.some he
  · have hn := mt h.halts_iff.mp hh
    exact Part.ext (fun v => iff_of_false
      (fun he => hn (he.choose)) (fun he => hh (he.choose)))

end UTMs.Binary14.Result

module

public import UTMs.Binary14.Result.Partrec
public import UTMs.Binary14.Result.Rounding

/-!
# An exact clock formula for unpadded source words

The initial row contains just the header, stack letters and trailer.
There is no gap offset. The size of this row can be odd, so it can be
recovered from the leading part of the final clock.
-/

@[expose] public section

namespace UTMs.Binary14.Result.Repeat

open List StateTransition

variable {Q : Type} (M : Binary.Machine Q)

def entries (c : Binary.Config Q) := (Binary.middle c).map entry

theorem ready (c : Binary.Config Q) : Ready c (entries c) := by
  have he : letters (entries c) = Binary.middle c := by
    simp [letters, entries, entry, Function.comp_def]
  constructor
  · rw [he]
    apply filter_eq_self.mpr
    intro x hx
    simp only [Binary.middle, Binary.cells, mem_append, mem_singleton, mem_replicate] at hx
    rcases hx with ((rfl | ⟨_, rfl⟩) | ⟨_, rfl⟩) | rfl <;> rfl
  · rw [he]; exact ⟨_, rfl⟩

variable [DecidableEq Q]

def word (c : Binary.Config Q) :=
  Encoding.word (target M) 0 (state c.tape.read (entries c))

theorem halts_iff (c : Binary.Config Q) :
    Halts machine.step (Binary.input .L (word M c)) ↔ Halts M.step c := by
  have h := Encoding.timed (target M) 0 (state c.tape.read (entries c)) (Expansion.phase_lt _)
  rw [Halts, word, Encoding.left_start]
  exact h.halts_iff.trans ((packet_simulation M).halts_iff ⟨_, ready c, rfl⟩)

variable {M} {c d : Binary.Config Q} {t : ℕ}

theorem packet_count {es : Entries Q} (hs : Ready c es) (hr : runFor M.step t c = some d)
    (hh : M.step d = none) :
    ∃ k, runFor (target M).tick k (state c.tape.read es) = some ⟨17, []⟩ ∧
      k + 496*es.length = 1712*es.length*2^(3*t) + answer d := by
  induction t generalizing es c with
  | zero =>
    cases hr
    refine ⟨_, simulate_stop M hs (Option.map_eq_none_iff.mp hh), ?_⟩
    rw [Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
    omega
  | succ t ih =>
    rw [runFor] at hr
    obtain ⟨u, hcu, hu⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨ys, hy, hl, h₁⟩ := simulate_one M hs hcu
    obtain ⟨k, h₂, hk⟩ := ih hy hu
    refine ⟨3472*es.length + k, ?_, ?_⟩
    · rw [runFor_add, h₁, Option.bind_some, h₂]
    · rw [hl, Nat.mul_assoc 1712, Nat.mul_assoc 8] at hk
      rw [Nat.mul_succ 3, Nat.pow_add, show (2:ℕ)^3 = 8 from rfl, Nat.mul_assoc 1712,
        ← Nat.mul_assoc es.length]
      omega

/-- On every source halt the final gap encodes the exact number of packet
operations, including the cost of terminating. -/
theorem exact_clock (hr : runFor M.step t c = some d) (hh : M.step d = none) :
    ∃ u ∈ eval machine.step (Binary.input .L (word M c)),
      clock u.tape + 496*(entries c).length =
        1712*(entries c).length*2^(3*t) + answer d := by
  obtain ⟨k, hk, he⟩ := packet_count (ready c) hr hh
  have h := Encoding.timed (target M) 0 (state c.tape.read (entries c)) (Expansion.phase_lt _)
  obtain ⟨u, hu, hg⟩ := h.read_clock hk
  rw [word, Encoding.left_start]
  exact ⟨u, hu, by rw [hg, Nat.zero_add]; exact he⟩

theorem correct (hr : runFor M.step t c = some d) (hh : M.step d = none)
    (hs : (entries c).length % 2 = 1) (hb : (entries c).length.log2 + 6 ≤ 2*t)
    (hv : answer d < 2^t) :
    compute read (word M c) = Part.some (answer d) := by
  obtain ⟨u, hu, hm⟩ := exact_clock hr hh
  rw [compute, Part.eq_some_iff.mpr hu]
  exact congrArg Part.some (recover_eq hs hb hv hm)

end UTMs.Binary14.Result.Repeat

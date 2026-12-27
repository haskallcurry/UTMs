module

public import UTMs.Binary14.Result.Sweeps

/-!
# An exact packet count from a finite run

The clock can start at any natural offset by extending the initial gap.
Every completed packet adds one unit. The residual fraction encodes the
last position of the counter.
-/

@[expose] public section

namespace UTMs.Binary14.Counter.Table

open List StateTransition Words Result

variable {α : Type} (T : Table α)

/-- Number of cells consumed by one complete packet. -/
def cells := (half T.costExp * 2) * T.period

def scale := (T.costExp + 2) + (3 + (4 + (T.rank + T.logJ)))

theorem scale_eq : half T.costExp * 2 * T.unitSize = 2^T.scale := by
  rw [scale, Nat.pow_add, Nat.pow_add 2 3, Nat.pow_add 2 4, Nat.pow_add 2 T.rank,
    Nat.pow_succ 2 (T.costExp+1)]
  rfl

theorem clock_size (n : ℕ) :
    T.cells * n + (half T.costExp * 2) * (17 * T.unitSize) =
      (18*n + 17) * 2^T.scale := by
  have hp : T.period = 18 * T.unitSize := by rw [period, unitSize]; omega
  rw [cells, hp, ← scale_eq, Nat.add_mul]
  exact (show ∀ x y k : ℕ, x * (18 * y) * k + x * (17 * y) =
    18 * k * (x * y) + 17 * (x * y) by intro x y k; ac_rfl) _ _ _

variable [DecidableEq α]

/-- At the start of a packet the clock records the initial offset plus
the number of packets already processed. -/
def Timed (n : ℕ) (c : Counter.Cfg α) (s : Config) : Prop :=
  c.pos < 18 ∧ ∃ u v t, T.Packed c.data u ∧ v.length = c.pos*T.unitSize ∧
    s = layout T.costExp t (T.cells*n) T.program (u ++ v)

variable {T}

theorem Timed.halts_iff {n : ℕ} {c : Counter.Cfg α} {s : Config} (h : T.Timed n c s) :
    Halts machine.step s ↔ Halts T.tick c := by
  obtain ⟨hq, u, v, t, hu, hv, rfl⟩ := h
  have r : T.Represents c ⟨T.program, u ++ v⟩ := ⟨hq, u, v, hu, hv, rfl⟩
  exact ((Words.simulate T.costExp).halts_iff
    (a := ⟨T.program, u ++ v⟩) ⟨T.program_cost, t, T.cells*n, rfl⟩).trans
    (T.simulate.halts_iff r)

theorem Timed.span_one {n : ℕ} {c d : Counter.Cfg α} {s : Config}
    (h : T.Timed n c s) (hs : T.tick c = some d) :
    ∃ s', T.Timed (n+1) d s' ∧ Watch.Span (2^depth T.costExp) s s' (suffix s') := by
  rcases c with ⟨q, xs⟩
  obtain ⟨hq, u, v, t, hu, hv, rfl⟩ := h
  change T.Packed xs u at hu
  cases hu with
  | nil => cases hs
  | @cons x xs p rest hp hrest =>
    cases hs
    obtain ⟨w, e, hw, he, hout⟩ := T.packed_of_samples
      (T.output_length x q hv) (fun _ ht _ hi => T.output_at x hv hq ht hi)
    obtain ⟨t', hr⟩ := cycle_span (T.read_packet hp) T.program_cost t (T.cells*n) (rest ++ v)
      (length_pos_iff.mp (by rw [hp.1]; exact T.period_pos))
    rw [append_assoc rest, hout, ← append_assoc rest, hp.1] at hr
    rw [append_assoc p]
    exact ⟨_, ⟨advance_lt _ _, _, _, t', hrest.append hw, he, by rw [Nat.mul_succ]; rfl⟩, hr⟩

theorem Timed.advance_one {n : ℕ} {c d : Counter.Cfg α} {s : Config}
    (h : T.Timed n c s) (hs : T.tick c = some d) :
    ∃ s', T.Timed (n+1) d s' ∧ Reaches step s s' := by
  obtain ⟨s', h', hr⟩ := h.span_one hs
  exact ⟨s', h', hr.forget.to_reflTransGen⟩

theorem Timed.span_many {n k : ℕ} {c d : Counter.Cfg α} {s : Config}
    (h : T.Timed n c s) (hk : 0 < k) (hr : runFor T.tick k c = some d) :
    ∃ s', T.Timed (n+k) d s' ∧ Watch.Span (k * 2^depth T.costExp) s s' (suffix s') := by
  induction k generalizing n c s with
  | zero => omega
  | succ k ih =>
    rw [runFor] at hr
    obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨s', h', hs⟩ := h.span_one hu
    by_cases hz : k = 0
    · subst k
      cases hv
      rw [Nat.one_mul]
      exact ⟨s', h', hs⟩
    obtain ⟨s'', h'', hs'⟩ := ih h' (by omega) hv
    rw [show n+(k+1) = n+1+k by omega, Nat.succ_mul, Nat.add_comm (_ * _)]
    exact ⟨_, h'', hs.trans hs'⟩

theorem Timed.advance_many {n k : ℕ} {c d : Counter.Cfg α} {s : Config}
    (h : T.Timed n c s) (hr : runFor T.tick k c = some d) :
    ∃ s', T.Timed (n+k) d s' ∧ Reaches step s s' := by
  by_cases hk : k = 0
  · subst k; cases hr; exact ⟨s, h, .refl⟩
  obtain ⟨s', h', hs⟩ := h.span_many (by omega) hr
  exact ⟨s', h', hs.forget.to_reflTransGen⟩

theorem Timed.end_gap {n : ℕ} {s : Config} (h : T.Timed n ⟨17, []⟩ s) :
    ∃ c ∈ eval step s, gap c.tape = (18*n + 17)*2^T.scale + 3 := by
  obtain ⟨_, _, v, t, hu, hv, rfl⟩ := h
  change v.length = 17*T.unitSize at hv
  change T.Packed [] _ at hu
  cases hu
  have he : v.length ≤ T.before := by
    rw [hv, unitSize, before, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have hp : pad T.before = pad v.length ++ pad (T.before-v.length) := by
    rw [pad, pad, pad, replicate_append_replicate, Nat.add_sub_of_le he]
  have hw := T.program_cost
  rw [program, hp, append_assoc, append_assoc] at hw ⊢
  obtain ⟨c, hc, hg⟩ := finish_pad hw t (T.cells*n)
  rw [hv, clock_size] at hg
  exact ⟨c, hc, hg⟩

theorem Timed.end_clock {n : ℕ} {s : Config} (h : T.Timed n ⟨17, []⟩ s) :
    ∃ c ∈ eval step s, clock c.tape = n := by
  obtain ⟨c, hc, hg⟩ := h.end_gap
  exact ⟨c, hc, clock_eq c.tape n T.scale hg⟩

theorem Timed.read_clock {n k : ℕ} {c : Counter.Cfg α} {s : Config} (h : T.Timed n c s)
    (hr : runFor T.tick k c = some ⟨17, []⟩) :
    ∃ y ∈ eval step s, clock y.tape = n+k := by
  obtain ⟨s', h', hs⟩ := h.advance_many hr
  rw [reaches_eval hs]
  exact h'.end_clock

end UTMs.Binary14.Counter.Table

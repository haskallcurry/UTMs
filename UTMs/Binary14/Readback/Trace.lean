module

public import UTMs.Binary14.Readback.Packets

/-!
# An exact packet trace, finite or infinite

A packet operation executes one whole program period. If the packet
queue is empty, the short final piece and the failed deletion together
take strictly less than a full period. Thus no observation after the
last packet operation can return a spurious packet.
-/

@[expose] public section

namespace UTMs.Binary14.Compact.Rules

open List State Watch
open Observe (trim trim_blanks)

variable {α : Type} [Nonempty α] {T : Rules α} {c : Counter.Cfg α} {s : Config} {g k : ℕ}

theorem Timed.past (h : T.Timed g c s) (he : runFor T.tick k c = none) :
    watch (k*2^T.depth) s = Part.none := by
  induction k generalizing g c s with
  | zero => cases he
  | succ k ih =>
    rw [runFor] at he
    cases hs : T.tick c with
    | none =>
      rcases c with ⟨q,_|⟨a,xs⟩⟩
      · apply none_of_le h.last.2.2
        have hp := T.h_pos
        have hq : q < 4 := h.1
        have hl := Nat.mul_le_mul_right (2*T.unitSize) (show q ≤ 3 by omega)
        rw [Nat.succ_mul k,← T.depth_eq]
        rw [unitSize] at hl ⊢
        omega
      · cases hs
    | some d =>
      rw [hs,Option.bind_some] at he
      have hk : 0 < k := by cases k <;> first | cases he | omega
      obtain ⟨u,hu,hr⟩ := h.span_one hs
      rw [Nat.succ_mul,Nat.add_comm,hr.skip (Nat.mul_pos hk (Nat.two_pow_pos _))]
      exact ih hu he

theorem measure_none (p : Route) (hq : c.pos < 4) (he : runFor T.tick k c = none) :
    T.measure p (T.input 0 c) k = Part.none := by
  have hk : 0 < k := by cases k <;> first | cases he | omega
  have hm := Route.same_monitor (fun z => T.parse (trim z))
    (by intro w n; rw [trim_blanks]) p (k*2^T.depth) (Binary.input L (T.input 0 c)).tape
  rw [measure,ite_eq_right hk.ne']
  refine hm.trans ?_
  change (watch (k*2^T.depth) (Binary.input L (T.input 0 c))).map _ = _
  rw [T.first_event _ _ (Nat.mul_pos hk (Nat.two_pow_pos _)),(T.timed 0 c hq).past he,
    Part.map_none]

theorem trace (p : Route) (hq : c.pos < 4) (k : ℕ) :
    T.measure p (T.input 0 c) k = Part.ofOption (runFor T.tick k c) := by
  cases h : runFor T.tick k c with
  | none => exact measure_none p hq h
  | some d => exact measure_ok p hq h

end UTMs.Binary14.Compact.Rules

module

public import UTMs.Binary14.Packet

/-!
# Simulating an arbitrary counter table

The counter is represented by the incomplete suffix of the word queue.
The invariant imposes no conditions on the bits of that suffix. A packet
completes precisely the needed number of new full periods of data.
-/

@[expose] public section

namespace UTMs.Binary14.Counter.Table

open List Words StateTransition

variable {α : Type} [DecidableEq α] (T : Table α)

inductive Packed : List α → Word → Prop
  | nil : Packed [] []
  | cons {x : α} {xs : List α} {p rest : Word} :
      T.Packet x p → Packed xs rest → Packed (x :: xs) (p ++ rest)

theorem Packed.append {T : Table α} {xs ys : List α} {u v : Word}
    (hu : T.Packed xs u) (hv : T.Packed ys v) : T.Packed (xs ++ ys) (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons h _ ih => rw [cons_append, append_assoc]; exact .cons h ih

theorem packed_input (xs : List α) : T.Packed xs (xs.flatMap T.packet) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (T.packet_ok x) ih

theorem packed_of_samples {xs : List α} {w : Word} {e : ℕ}
    (hl : w.length = xs.length*T.period + e)
    (hs : ∀ t (ht : t < xs.length), ∀ i < T.samples,
      w[t*T.period + (T.before + 16*i)]? = (T.code xs[t])[i]?) :
    ∃ u v, T.Packed xs u ∧ v.length = e ∧ w = u ++ v := by
  induction xs generalizing w with
  | nil => exact ⟨[], w, .nil, by simpa using hl, rfl⟩
  | cons x xs ih =>
    rw [length_cons, Nat.succ_mul] at hl
    have hp : T.Packet x (w.take T.period) := by
      refine ⟨by rw [length_take, Nat.min_eq_left (by omega)], ?_⟩
      intro i hi
      have hb := T.sizes
      rw [getElem?_take, ite_eq_left (by omega)]
      simpa only [Nat.zero_mul, Nat.zero_add, getElem_cons_zero] using!
        hs 0 (by simp) i hi
    obtain ⟨u, v, hu, hv, he⟩ := ih (w := w.drop T.period) (by rw [length_drop]; omega) (by
      intro t ht i hi
      have h := hs (t+1) (by rw [length_cons]; omega) i hi
      rw [Nat.succ_mul, Nat.add_comm (t*T.period), Nat.add_assoc, getElem_cons_succ] at h
      rw [getElem?_drop]
      exact h)
    refine ⟨_, v, .cons hp hu, hv, ?_⟩
    rw [append_assoc, ← he, take_append_drop]

def Represents (c : Counter.Cfg α) (s : Words.Cfg) : Prop :=
  c.pos < 18 ∧ ∃ u tail, T.Packed c.data u ∧ tail.length = c.pos*T.unitSize ∧
    s = ⟨T.program, u ++ tail⟩

theorem simulate : Simulates T.tick Words.tick T.Represents where
  step := by
    rintro ⟨q, xs⟩ _ _ ⟨hq, u, tail, hu, htail, rfl⟩ hstep
    change T.Packed xs u at hu
    cases hu with
    | nil => cases hstep
    | @cons x xs p rest hp hrest =>
      cases hstep
      obtain ⟨v, e, hv, he, hout⟩ := T.packed_of_samples
        (T.output_length x q htail) (fun _ ht _ hi => T.output_at x htail hq ht hi)
      have hr := (T.read_packet hp).cycle (rest ++ tail) (price_ne_nil T.program_cost)
      rw [append_assoc rest, hout, ← append_assoc rest] at hr
      rw [append_assoc p]
      exact ⟨_, ⟨advance_lt _ _, _, _, hrest.append hv, he, rfl⟩, hr⟩
  stop := by
    rintro ⟨q, xs⟩ _ ⟨hq, u, tail, hu, htail, rfl⟩ hs
    change T.Packed xs u at hu
    cases hu with
    | nil => exact T.drain_pad hq htail
    | cons => cases hs

def input (xs : List α) : Config := Words.init T.costExp T.program (xs.flatMap T.packet)

theorem input_correct (xs : List α) :
    Halts machine.step (T.input xs) ↔ Halts T.tick ⟨0, xs⟩ := by
  refine (Words.interpreter_correct T.program_cost _).trans (T.simulate.halts_iff ?_)
  refine ⟨by change 0 < 18; decide, _, [], T.packed_input xs, ?_, ?_⟩
  · simp
  · simp

end UTMs.Binary14.Counter.Table

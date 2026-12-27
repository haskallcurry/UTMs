module

public import UTMs.Binary14.Compact.Schedule

/-!
# From a single active panel to a whole queue of packets

A packet consists of 156h logical bits. Only the interval starting at
149h is active. The incomplete part of the last packet has length
q · 39h, so it never reaches that interval.
-/

@[expose] public section

namespace UTMs.Binary14.Compact.Rules

open List

variable {α : Type} (T : Rules α)

def period := 156*T.h
def unitSize := 39*T.h
def before := 149*T.h

def program := idle T.before ++ T.panelProg ++ idle (5*T.h)

def packet (x : α) := replicate T.before false ++ T.initialPanel x ++ replicate (5*T.h) false

def Packet (x : α) (w : Bits) : Prop :=
  w.length = T.period ∧ ∃ v, T.Panel x v ∧ At w T.before v

theorem packet_ok (x : α) : T.Packet x (T.packet x) := by
  refine ⟨?_, _, T.initial_ok x, ?_⟩
  · rw [packet, length_append, length_append, length_replicate, length_replicate,
      panel_length _ (T.initial_ok x), period, before]; omega
  · exact ⟨_, _, rfl, length_replicate⟩

theorem read {w : Bits} {x : α} (h : T.Packet x w) :
    Build T.program w (T.raw x) (200*T.h) := by
  obtain ⟨hl, v, hv, hp⟩ := h
  have t := (T.panel_ok hv).pad _ hp hl
  rw [panel_length _ hv, show T.period - T.before - 2*T.h = 5*T.h by rw [period, before]; omega] at t
  exact t

theorem program_length (x : α) : T.program.length = 2^T.depth := by
  have h := (T.read (T.packet_ok x)).cost
  rw [(T.packet_ok x).1, period] at h
  rw [← T.depth_eq]; omega

inductive Packed : List α → Bits → Prop
  | nil : Packed [] []
  | cons {x : α} {xs : List α} {p rest : Bits} :
      T.Packet x p → Packed xs rest → Packed (x :: xs) (p ++ rest)

theorem Packed.append {T : Rules α} {xs ys : List α} {u v : Bits}
    (hu : T.Packed xs u) (hv : T.Packed ys v) : T.Packed (xs ++ ys) (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons h _ ih => rw [cons_append, append_assoc]; exact .cons h ih

theorem packed_input (xs : List α) : T.Packed xs (xs.flatMap T.packet) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (T.packet_ok x) ih

theorem packed_of_panels {xs : List α} {w : Bits} {e : ℕ}
    (hl : w.length = xs.length*T.period + e)
    (hs : ∀ t (ht : t < xs.length), ∃ u, T.Panel xs[t] u ∧ At w (t*T.period+T.before) u) :
    ∃ u v, T.Packed xs u ∧ v.length = e ∧ w = u ++ v := by
  induction xs generalizing w with
  | nil => exact ⟨[], w, .nil, by simpa using hl, rfl⟩
  | cons x xs ih =>
    rw [length_cons, Nat.succ_mul] at hl
    have hp : T.Packet x (w.take T.period) := by
      obtain ⟨u, hu, ht⟩ := hs 0 (by simp)
      rw [Nat.zero_mul, Nat.zero_add] at ht
      refine ⟨by rw [length_take, Nat.min_eq_left (by omega)], u, hu, ht.take _ ?_⟩
      rw [panel_length _ hu, period, before]; omega
    obtain ⟨u, v, hu, hv, he⟩ := ih (w := w.drop T.period) (by rw [length_drop]; omega) (by
      intro t ht
      obtain ⟨u, hu, h⟩ := hs (t+1) (by rw [length_cons]; omega)
      rw [Nat.succ_mul] at h
      have hh := h.suffix T.period (by omega)
      rw [show t*T.period + T.period + T.before - T.period = t*T.period+T.before by omega] at hh
      exact ⟨u, hu, hh⟩)
    refine ⟨_, v, .cons hp hu, hv, ?_⟩
    rw [append_assoc, ← he, take_append_drop]

theorem output (x : α) {q : ℕ} (hq : q < 4) {w : Bits} (hw : w.length = q*T.unitSize) :
    ∃ u v, T.Packed (T.out x q) u ∧ v.length = advance q (T.move x)*T.unitSize ∧
      w ++ T.raw x = u ++ v := by
  apply T.packed_of_panels
  · rw [length_append, hw, raw_length, length_out, period, unitSize]
    have he := congrArg (· * (39*T.h)) (advance_count q (T.move x))
    simp only [Nat.add_mul, Nat.mul_assoc] at he ⊢
    rw [show 156*T.h = 4*(39*T.h) by omega, Nat.mul_left_comm (count q (T.move x)) 4]
    omega
  · intro t ht
    obtain ⟨u, hu, h⟩ := T.raw_panel x hq ht
    have h' := h.left w
    have hgrid : q*39 + (32 + 39*grid q t) = t*156+149 := by unfold grid; omega
    rw [hw, unitSize, ← Nat.mul_assoc, ← Nat.add_mul, hgrid, Nat.add_mul,
      Nat.mul_assoc t] at h'
    exact ⟨u, hu, h'⟩

end UTMs.Binary14.Compact.Rules

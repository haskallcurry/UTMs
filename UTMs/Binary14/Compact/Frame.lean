module

public import UTMs.Binary14.Compact.Table

/-!
# Shared interface for four-position packet programs

Both physical layouts have a single active panel, ending at position
151h. The compiler supplies the reader for that panel and proves
that it exposes the correct children. Queue evolution, timing and
the input convention then work independently of the lookup layout.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List

structure Frame {α : Type} (T : Rules α) where
  scale : ℕ
  h : ℕ
  h_pos : 0 < h
  scale_eq : 2*h = 2^scale
  before : ℕ
  before_gt : 117*h < before
  Panel : α → Bits → Prop
  initialPanel : α → Bits
  panelProg : Bits
  raw : α → Bits
  panel_end : ∀ {x v}, Panel x v → before+v.length = 151*h
  initial_ok : ∀ x, Panel x (initialPanel x)
  panel_ok : ∀ {x v}, Panel x v → Build panelProg v (raw x) (200*h)
  raw_length : ∀ x, (raw x).length = ((3+(T.move x).code)*39)*h
  expose : ∀ (x : α) {q t : ℕ}, q < 4 → ∀ ht : t < (T.out x q).length,
    ∀ {w : Bits}, w.length = q*(39*h) →
      ∃ u, Panel (T.out x q)[t] u ∧ At (w ++ raw x) (t*(156*h)+before) u

namespace Frame

variable {α : Type} {T : Rules α} (P : Frame T)

def depth := 8+P.scale

theorem depth_eq : 512*P.h = 2^P.depth := by
  rw [depth,Nat.pow_add,← P.scale_eq]
  omega

def period := 156*P.h
def unitSize := 39*P.h

def program := idle P.before ++ P.panelProg ++ idle (5*P.h)

def packet (x : α) := replicate P.before false ++ P.initialPanel x ++ replicate (5*P.h) false

def Packet (x : α) (w : Bits) : Prop :=
  w.length = P.period ∧ ∃ v, P.Panel x v ∧ At w P.before v

theorem packet_ok (x : α) : P.Packet x (P.packet x) := by
  refine ⟨?_, _, P.initial_ok x, ?_⟩
  · rw [packet, length_append, length_append, length_replicate, length_replicate,
      period]
    have := P.panel_end (P.initial_ok x)
    omega
  · exact ⟨_, _, rfl, length_replicate⟩

theorem read {w : Bits} {x : α} (h : P.Packet x w) :
    Build P.program w (P.raw x) (200*P.h) := by
  obtain ⟨hl, v, hv, hp⟩ := h
  have t := (P.panel_ok hv).pad _ hp hl
  have := P.panel_end hv
  rw [show P.period - P.before - v.length = 5*P.h by rw [period]; omega] at t
  exact t

theorem program_length (x : α) : P.program.length = 2^P.depth := by
  have h := (P.read (P.packet_ok x)).cost
  rw [(P.packet_ok x).1, period] at h
  rw [← P.depth_eq]; omega

inductive Packed : List α → Bits → Prop
  | nil : Packed [] []
  | cons {x : α} {xs : List α} {p rest : Bits} :
      P.Packet x p → Packed xs rest → Packed (x :: xs) (p ++ rest)

theorem Packed.append {P : Frame T} {xs ys : List α} {u v : Bits}
    (hu : P.Packed xs u) (hv : P.Packed ys v) : P.Packed (xs ++ ys) (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons h _ ih => rw [cons_append, append_assoc]; exact .cons h ih

theorem packed_input (xs : List α) : P.Packed xs (xs.flatMap P.packet) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .cons (P.packet_ok x) ih

theorem packed_of_panels {xs : List α} {w : Bits} {e : ℕ}
    (hl : w.length = xs.length*P.period + e)
    (hs : ∀ t (ht : t < xs.length), ∃ u, P.Panel xs[t] u ∧ At w (t*P.period+P.before) u) :
    ∃ u v, P.Packed xs u ∧ v.length = e ∧ w = u ++ v := by
  induction xs generalizing w with
  | nil => exact ⟨[], w, .nil, by simpa using hl, rfl⟩
  | cons x xs ih =>
    rw [length_cons, Nat.succ_mul] at hl
    have hp : P.Packet x (w.take P.period) := by
      obtain ⟨u, hu, ht⟩ := hs 0 (by simp)
      rw [Nat.zero_mul, Nat.zero_add] at ht
      refine ⟨by rw [length_take, Nat.min_eq_left (by omega)], u, hu, ht.take _ ?_⟩
      rw [P.panel_end hu,period]; omega
    obtain ⟨u, v, hu, hv, he⟩ := ih (w := w.drop P.period) (by rw [length_drop]; omega) (by
      intro t ht
      obtain ⟨u, hu, h⟩ := hs (t+1) (by rw [length_cons]; omega)
      rw [Nat.succ_mul] at h
      have hh := h.suffix P.period (by omega)
      rw [show t*P.period + P.period + P.before - P.period = t*P.period+P.before by omega] at hh
      exact ⟨u, hu, hh⟩)
    refine ⟨_, v, .cons hp hu, hv, ?_⟩
    rw [append_assoc, ← he, take_append_drop]

theorem output (x : α) {q : ℕ} (hq : q < 4) {w : Bits} (hw : w.length = q*P.unitSize) :
    ∃ u v, P.Packed (T.out x q) u ∧ v.length = advance q (T.move x)*P.unitSize ∧
      w ++ P.raw x = u ++ v := by
  apply P.packed_of_panels
  · rw [length_append, hw, P.raw_length, Rules.length_out, period, unitSize]
    have he := congrArg (· * (39*P.h)) (advance_count q (T.move x))
    simp only [Nat.add_mul, Nat.mul_assoc] at he ⊢
    rw [show 156*P.h = 4*(39*P.h) by omega, Nat.mul_left_comm (count q (T.move x)) 4]
    omega
  · intro t ht
    exact P.expose x hq ht hw

end Frame

end UTMs.Binary14.Compact

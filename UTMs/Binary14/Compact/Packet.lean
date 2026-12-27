module

public import UTMs.Binary14.Compact.Schedule
public import UTMs.Binary14.Compact.Frame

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

def frame : Frame T where
  scale := T.scale
  h := T.h
  h_pos := T.h_pos
  scale_eq := T.scale_eq
  before := T.before
  before_gt := Nat.mul_lt_mul_of_pos_right (by decide : 117 < 149) T.h_pos
  Panel := T.Panel
  initialPanel := T.initialPanel
  panelProg := T.panelProg
  raw := T.raw
  panel_end := by
    intro x v hv
    rw [before,T.panel_length hv]
    omega
  initial_ok := T.initial_ok
  panel_ok := T.panel_ok
  raw_length := T.raw_length
  expose := by
    intro x q t hq ht w hw
    obtain ⟨u,hu,h⟩ := T.raw_panel x hq ht
    have h' := h.left w
    have hgrid : q*39 + (32 + 39*grid q t) = t*156+149 := by unfold grid; omega
    rw [hw, ← Nat.mul_assoc, ← Nat.add_mul, hgrid, Nat.add_mul,Nat.mul_assoc t] at h'
    exact ⟨u,hu,h'⟩

abbrev Packed := T.frame.Packed

theorem packet_ok (x : α) : T.Packet x (T.packet x) := T.frame.packet_ok x

theorem read {w : Bits} {x : α} (h : T.Packet x w) :
    Build T.program w (T.raw x) (200*T.h) := T.frame.read h

theorem program_length (x : α) : T.program.length = 2^T.depth := T.frame.program_length x

theorem packed_input (xs : List α) : T.Packed xs (xs.flatMap T.packet) :=
  T.frame.packed_input xs

theorem output (x : α) {q : ℕ} (hq : q < 4) {w : Bits} (hw : w.length = q*T.unitSize) :
    ∃ u v, T.Packed (T.out x q) u ∧ v.length = advance q (T.move x)*T.unitSize ∧
      w ++ T.raw x = u ++ v := T.frame.output x hq hw

end UTMs.Binary14.Compact.Rules

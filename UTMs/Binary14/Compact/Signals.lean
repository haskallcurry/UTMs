module

public import UTMs.Binary14.Compact.Printer

/-!
# The eight groups of signals

The first group reads the address. Eight pulses control the number of
counter units written. They are interleaved with seven fixed lookup
regions. The last group reads the complement of the address.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List
open Counter (Shift)

def weight (i : ℕ) := [14,10,5,10,7,3,12,17][i]?.getD 0
def space (i : ℕ) := [0,0,1,0,1,0,1,1][i]?.getD 0

def pulseUnits (a : Shift) (i : ℕ) :=
  weight i + (ctl a i).toNat * weight i + space i

def leadUnits (a : Shift) (g : ℕ) :=
  let v := pulseUnits a
  match g with
  | 0 => 2+v 0
  | 1 => v 1
  | 2 => v 2
  | 3 => v 3+v 4
  | 4 => v 5
  | 5 => v 6
  | 6 => v 7
  | _ => 5

def leadCost (g : ℕ) := [32,20,11,35,6,25,35,5][g]?.getD 0

namespace Rules

variable {α : Type} (T : Rules α)

def op (i : ℕ) := signal (weight i*T.h) (space i*T.h)

def response (x : α) (i : ℕ) :=
  pulse (weight i*T.h) (ctl (T.move x) i) ++ replicate (space i*T.h) false

theorem op_ok (i : ℕ) (x : α) :
    Build (T.op i) (coded [ctl (T.move x) i]) (T.response x i) ((2*weight i+space i)*T.h) := by
  rw [Nat.add_mul, Nat.mul_assoc]
  exact signal_ok _ _ _

theorem response_length (x : α) (i : ℕ) :
    (T.response x i).length = pulseUnits (T.move x) i * T.h := by
  simp only [response, length_append, length_replicate, pulse_length, pulseUnits,
    Nat.add_mul, Nat.mul_assoc]

def controls (g : ℕ) : Bits :=
  match g with
  | 0 => scan T.k T.width ++ T.op 0
  | 1 => T.op 1
  | 2 => T.op 2
  | 3 => T.op 3 ++ T.op 4
  | 4 => T.op 5
  | 5 => T.op 6
  | 6 => T.op 7
  | _ => signal 0 T.h ++ scan T.k T.width

def headOut (x : α) (g : ℕ) : Bits :=
  match g with
  | 0 => wake T.k T.width (T.number x) false ++ T.response x 0
  | 1 => T.response x 1
  | 2 => T.response x 2
  | 3 => T.response x 3 ++ T.response x 4
  | 4 => T.response x 5
  | 5 => T.response x 6
  | 6 => T.response x 7
  | _ => replicate T.h false ++ wake T.k T.width (T.number x) true

theorem controls_ok (x : α) {g : ℕ} (hg : g < 8) :
    Build (T.controls g) (coded (T.code x g)) (T.headOut x g) (leadCost g * T.h) := by
  have ha (f : Bool) := scan_ok T.k T.width (T.number x) f
  simp only [← T.r_eq, T.h_eq] at ha
  match g with
  | 0 =>
    have h := (ha false).append (T.op_ok 0 x)
    rw [show 2*(2*T.h)+(2*weight 0+space 0)*T.h = leadCost 0*T.h from by
      change 2*(2*T.h)+28*T.h=32*T.h; omega] at h
    rw [code, coded_append]
    exact h
  | 1 => exact T.op_ok 1 x
  | 2 => exact T.op_ok 2 x
  | 3 =>
    have h := (T.op_ok 3 x).append (T.op_ok 4 x)
    rw [← Nat.add_mul] at h
    exact h
  | 4 => exact T.op_ok 5 x
  | 5 => exact T.op_ok 6 x
  | 6 => exact T.op_ok 7 x
  | 7 =>
    have h := (signal_ok 0 T.h false).append (ha true)
    rw [show 2*0+T.h+2*(2*T.h) = leadCost 7*T.h by change _ = 5*T.h; omega] at h
    exact h
  | _+8 => omega

theorem address_lengths (x : α) :
    (wake T.k T.width (T.number x) false).length = 2*T.h + T.number x*T.width ∧
    (wake T.k T.width (T.number x) true).length + T.number x*T.width = 4*T.h := by
  have h := wake_length T.k T.width (T.number x) (by rw [← r_eq]; exact T.label_lt x)
  rw [← r_eq, h_eq] at h
  omega

theorem head_length (x : α) {g : ℕ} (hg : g < 7) :
    (T.headOut x g).length = leadUnits (T.move x) g * T.h +
      (if g = 0 then T.number x*T.width else 0) := by
  match g with
  | 0 =>
    rw [headOut, length_append, (T.address_lengths x).1, response_length]
    change _ = (2 + pulseUnits (T.move x) 0)*T.h + T.number x*T.width
    rw [Nat.add_mul]; omega
  | 1 | 2 | 3 | 4 | 5 | 6 =>
    simp only [headOut, leadUnits, length_append, response_length, Nat.add_mul,
      Nat.succ_ne_zero, ↓reduceIte, Nat.add_zero]
  | _+7 => omega

theorem last_length (x : α) :
    (T.headOut x 7).length + T.number x*T.width = 5*T.h := by
  change (replicate T.h false ++ _).length + _ = _
  rw [length_append, length_replicate, Nat.add_assoc, (T.address_lengths x).2]
  omega

end Rules

end UTMs.Binary14.Compact

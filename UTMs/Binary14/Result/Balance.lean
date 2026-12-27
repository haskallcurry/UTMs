module

public import UTMs.Binary14.Expansion

/-!
# Balancing the first two passes

A normal letter uses 18 packets on the first pass and 19 on the second.
A letter with an extra packet uses 19 then 18. Both reach the same
19-packet layout after exactly 37 packet steps. The counter returns to
its starting phase after each block.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open Counter Expansion

/-- Mode of a block in one of the first two passes. -/
def mode (second long : Bool) : Shift :=
  if second then (if long then .up else .same) else (if long then .down else .up)

def size : Shift → ℕ
  | .up => 18
  | _ => 19

def resultSize : Shift → ℕ
  | .down => 18
  | _ => 19

theorem size_first (f : Bool) : size (mode false f) = 18 + f.toNat := by cases f <;> rfl

theorem size_mid (f : Bool) : resultSize (mode false f) = size (mode true f) := by
  cases f <;> rfl

theorem size_last (f : Bool) : resultSize (mode true f) = 19 := by cases f <;> rfl

theorem combined (f : Bool) : size (mode false f) + size (mode true f) = 37 := by
  cases f <;> rfl

/-- Only the first eighteen packets change the counter. -/
def change (a : Shift) (j : ℕ) := if j < 18 then a else .same

def incoming (p : Bool) (a : Shift) (j : ℕ) :=
  match a with
  | .up => (phase p + j) % 18
  | .same => phase p
  | .down => (phase p + 18 - min j 18) % 18

/-- First output index for input packet j. -/
def place (p : Bool) (a : Shift) (j : ℕ) :=
  match a with
  | .up => j + (phase p + j) / 18
  | .same => j
  | .down => if phase p < min j 18 then j-1 else j

theorem balanced (a : Shift) (p : Bool) :
    incoming p a (size a) = phase p ∧ place p a (size a) = resultSize a := by
  cases a <;> cases p <;> decide

theorem begin_block (a : Shift) (p : Bool) :
    incoming p a 0 = phase p ∧ place p a 0 = 0 := by
  cases a <;> cases p <;> decide

theorem incoming_ne (a : Shift) (j : ℕ) :
    incoming false a j ≠ incoming true a j := by
  cases a <;> simp only [incoming, phase, Bool.false_eq_true, ↓reduceIte] <;> omega

theorem next_index {a : Shift} {j : ℕ} (p : Bool) (hj : j < size a) :
    advance (incoming p a j) (change a j) = incoming p a (j+1) ∧
    place p a j + countOut (incoming p a j) (change a j) = place p a (j+1) := by
  have hn : j < 19 := by cases a <;> simp only [size] at hj <;> omega
  have he : ∀ i : Fin 19, i.val < size a →
      advance (incoming p a i.val) (change a i.val) = incoming p a (i.val+1) ∧
      place p a i.val + countOut (incoming p a i.val) (change a i.val) =
        place p a (i.val+1) := by cases a <;> cases p <;> decide
  exact he ⟨j, hn⟩ hj

end UTMs.Binary14.Result

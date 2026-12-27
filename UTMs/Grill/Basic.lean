module

public import UTMs.Simulation
public import Mathlib.Data.List.Rotate

/-!
# Grill Tag

The program is a cyclic list of natural numbers. A run consumes the front bit
and appends a grill only on a one. We represent the program with its current
run first. This keeps both the transition and the rotation invariant simple.
-/

@[expose] public section

namespace UTMs.Grill

open List

/-- The alternating word `0(10)^k`. -/
def grill : ℕ → List Bool
  | 0 => [false]
  | k + 1 => false :: true :: grill k

@[simp] theorem length_grill (k : ℕ) : (grill k).length = 2 * k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [grill, length_cons, ih]; omega

theorem grill_snoc (k : ℕ) : grill (k+1) = grill k ++ [true, false] := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (false :: true :: ·) ih

structure Config where
  program : List ℕ
  queue : List Bool
  deriving DecidableEq, Repr

/-- The empty queue halts. We require nonempty programs in the simulation. -/
def step : Config → Option Config
  | ⟨k :: ks, b :: bs⟩ => some ⟨ks ++ [k], bs ++ if b then grill k else []⟩
  | _ => none

end UTMs.Grill

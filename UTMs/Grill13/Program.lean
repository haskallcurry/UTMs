module

public import UTMs.Grill13.Encoder
public import UTMs.Grill13.Machine

/-!
# Left boundary and program sweeps

The cut between the program and the queue is fixed. A request scans the
left side of the cut in state 0. A reply scans the right side in either
state. When the output bit is one the last program cell is temporarily
`q`. After the queue returns, this cell sends the extra state-1 command.
-/

@[expose] public section

namespace UTMs.Grill13

open Sym List StateTransition

def request (l r : List Sym) : Config := ⟨false, Tape.atLeft q l r⟩
def send (s : Bool) (l r : List Sym) : Config := ⟨s, Tape.atRight q l r⟩

/-- Left halves are stored in reverse tape order. -/
def boundary (t : ℕ) : List Sym := replicate t p ++ [P, P]

/-- Every visit adds exactly one cell, even when the tape on the right is empty. -/
theorem reflect (t : ℕ) (r : List Sym) :
    runFor step (7 + 2*t) (request (boundary t) r) =
      some (send true (boundary (t+1)) r) := by
  induction t generalizing r with
  | zero => rfl
  | succ t ih =>
    rw [show 7 + 2*(t+1) = ((7 + 2*t) + 1) + 1 by omega, runFor]
    change runFor step ((7 + 2*t) + 1) (request (boundary t) (P :: r)) = _
    rw [runFor_add, ih]
    rfl

def progBit (b : Bool) : Sym := if b then P else p

def store (t : ℕ) (w : List Bool) : List Sym :=
  w.reverse.map progBit ++ boundary t

theorem store_snoc (t : ℕ) (w : List Bool) (b : Bool) :
    store t (w ++ [b]) = progBit b :: store t w := by
  simp [store]

def pending (t : ℕ) (w : List Bool) (b : Bool) : List Sym :=
  if b then q :: (store t w).tail else store t w

theorem Scan.finish {u v : List Bool} (h : Scan u v true) (t : ℕ) (r : List Sym) :
    step (request (pending t v true) r) = some (send true (store t v) r) := by
  cases h with
  | snoc =>
    simp only [pending, store_snoc]
    rfl

private theorem flip_cell (d : Bool) (l r : List Sym) :
    step (send false l (progBit d :: r)) = some (request l (progBit (!d) :: r)) := by
  cases d <;> rfl

/-- A request implements the inclusive prefix XOR on the whole program. -/
theorem Scan.sweep {u v : List Bool} {b : Bool} (h : Scan u v b) (t : ℕ) (r : List Sym) :
    Reaches step (request (store t u) r)
      (send (!b) (pending (t+1) v b) r) := by
  induction h generalizing r with
  | nil => exact reaches_of_runFor (reflect t r)
  | @snoc u v b h c ih =>
    rw [store_snoc]
    refine .head (b := request (store t u) (progBit (!(b ^^ c)) :: r)) ?_ ?_
    · cases (b ^^ c) <;> rfl
    refine (ih _).trans ?_
    have last : step (send true (store (t+1) v) (progBit (!c) :: r)) =
        some (send (!c) (pending (t+1) (v ++ [c]) c) r) := by
      simp only [pending, store_snoc]
      cases c <;> rfl
    cases b
    · simpa [pending] using Relation.ReflTransGen.single (r := fun s s' => s' ∈ step s) last
    · refine .head (flip_cell _ _ _) ?_
      simp only [Bool.not_not, Bool.true_xor]
      exact .head (h.finish _ _) (.single last)

end UTMs.Grill13

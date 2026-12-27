module

public import UTMs.Binary.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.DeriveFintype

/-!
# Fourteen working states and two symbols

The program sweep adapts the prefix-XOR reader of the supplied
`grill_walkers.md` (CC BY-SA 4.0). Each D consumes one physical bit.
Each A appends 1 on zero and 01 on one. C on zero is undefined.
-/

@[expose] public section

namespace UTMs.Binary14

inductive State
  | A | B | C | D | F | I | J | L | M | U | V | W | X | Y
  deriving DecidableEq, Repr, Fintype

open State Binary

theorem dimensions : Fintype.card State = 14 ∧ Fintype.card Bool = 2 := by decide

def left (b : Bool) (q : State) : Option (Action State) := some ⟨b, .left, q⟩
def right (b : Bool) (q : State) : Option (Action State) := some ⟨b, .right, q⟩

def table : State → Bool → Option (Action State)
  | A, false => right false B
  | A, true => right true A
  | B, false => right false J
  | B, true => right true A
  | C, false => none
  | C, true => left true L
  | D, false => right true F
  | D, true => right true D
  | F, false => right false C
  | F, true => left false C
  | I, false => right false J
  | I, true => right true I
  | J, false => left true D
  | J, true => right true I
  | L, false => left false M
  | L, true => left true L
  | M, false => left true Y
  | M, true => left true L
  | U, false => right false A
  | U, true => right true V
  | V, false => right false U
  | V, true => right true W
  | W, false => right false D
  | W, true => right true X
  | X, false => right true W
  | X, true => right false U
  | Y, false => right false U
  | Y, true => right true F

def machine : Binary.Machine State :=
  ⟨[A, B, C, D, F, I, J, L, M, U, V, W, X, Y], by intro q; cases q <;> decide, table⟩

abbrev Config := Binary.Config State
abbrev step := machine.step

theorem halting_instruction (c : Config) :
    step c = none ↔ c.state = C ∧ c.tape.read = false := by
  rcases c with ⟨s, l, z, r⟩
  cases s <;> cases z <;> simp [step, Binary.Machine.step, Binary.Machine.fetch, machine, table,
    left, right]

/-- At the first cell to the right of a cut. -/
def fwd (q : State) (l r : List Bool) : Config := ⟨q, Tape.atRight false l r⟩

/-- At the first cell to the left of a cut. -/
def back (q : State) (l r : List Bool) : Config := ⟨q, Tape.atLeft false l r⟩

end UTMs.Binary14

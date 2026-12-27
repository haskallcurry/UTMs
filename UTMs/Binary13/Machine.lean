module

public import UTMs.Binary.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.DeriveFintype

/-!
# Thirteen working states, two symbols

The left end uses the prefix XOR reader in the supplied Grill Tag walkers
(CC BY-SA 4.0). The three states A, B and I count zeros modulo two.
Only P on zero is undefined.
-/

@[expose] public section

namespace UTMs.Binary13

inductive State
  | A | B | D | F | I | J | L | M | P | U | V | W | X
  deriving DecidableEq, Repr, Fintype

open State Binary

theorem dimensions : Fintype.card State = 13 ∧ Fintype.card Bool = 2 := by decide

def left (b : Bool) (q : State) : Option (Action State) := some ⟨b, .left, q⟩
def right (b : Bool) (q : State) : Option (Action State) := some ⟨b, .right, q⟩

def table : State → Bool → Option (Action State)
  | A, false => right false B
  | A, true => right true A
  | B, false => right false I
  | B, true => right true B
  | D, false => right true J
  | D, true => right true D
  | F, false => right false U
  | F, true => left false D
  | I, false => right true M
  | I, true => right true A
  | J, false => right false P
  | J, true => left false L
  | L, false => left false M
  | L, true => left true L
  | M, false => left true F
  | M, true => left true L
  | P, false => none
  | P, true => left true L
  | U, false => right false A
  | U, true => right true V
  | V, false => right false U
  | V, true => right true W
  | W, false => right false D
  | W, true => right true X
  | X, false => right true W
  | X, true => right false U

def machine : Binary.Machine State :=
  ⟨[A, B, D, F, I, J, L, M, P, U, V, W, X], by intro q; cases q <;> decide, table⟩

abbrev Config := Binary.Config State
abbrev step := machine.step

theorem halting_instruction (c : Config) :
    step c = none ↔ c.state = P ∧ c.tape.read = false := by
  rcases c with ⟨s, l, z, r⟩
  cases s <;> cases z <;> simp [step, Binary.Machine.step, Binary.Machine.fetch, machine, table,
    left, right]

def fwd (q : State) (l r : List Bool) : Config := ⟨q, Tape.atRight false l r⟩
def back (q : State) (l r : List Bool) : Config := ⟨q, Tape.atLeft false l r⟩

end UTMs.Binary13

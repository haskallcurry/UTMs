module

public import UTMs.Machine
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.DeriveFintype

/-!
# The two-state, thirteen-symbol machine

The two working states are `false` (0) and `true` (1). The symbols `gt` and
`lt` stand for `>` and `<`. Both ends of the tape use the same blank `q`.

The table adapts ais523's Grill Tag interpreter
(https://codegolf.stackexchange.com/a/265539, CC BY-SA 4.0).
-/

@[expose] public section

namespace UTMs.Grill13

inductive Sym
  | p | P | q | gt | lt | i | I | a | A | x | X | e | o
  deriving DecidableEq, Repr, Fintype

open Sym Dir

theorem dimensions : Fintype.card Bool = 2 ∧ Fintype.card Sym = 13 := by decide

/-- Each row gives the state-0 and state-1 instructions, in that order. -/
def table (s : Bool) (z : Sym) : Instr Sym Bool :=
  let row := fun (l r : Instr Sym Bool) => if s then r else l
  match z with
  | p  => row ⟨P,  left,  some false⟩ ⟨q,  right, some false⟩
  | P  => row ⟨p,  left,  some false⟩ ⟨p,  right, some true⟩
  | q  => row ⟨P,  right, some true⟩  ⟨o,  left,  some false⟩
  | gt => row ⟨lt, right, some false⟩ ⟨lt, right, some true⟩
  | lt => row ⟨gt, left,  some false⟩ ⟨lt, left,  some false⟩
  | i  => row ⟨a,  right, some false⟩ ⟨lt, left,  some true⟩
  | I  => row ⟨A,  right, some false⟩ ⟨lt, right, some false⟩
  | a  => row ⟨x,  left,  some false⟩ ⟨i,  left,  some true⟩
  | A  => row ⟨X,  left,  some false⟩ ⟨I,  left,  some true⟩
  | x  => row ⟨A,  right, some false⟩ ⟨A,  right, some true⟩
  | X  => row ⟨a,  right, some false⟩ ⟨a,  right, some true⟩
  | e  => row ⟨o,  left,  some false⟩ ⟨e,  left,  none⟩
  | o  => row ⟨e,  left,  some true⟩  ⟨A,  right, some true⟩

def machine : Machine Sym Bool := ⟨q, table⟩

abbrev Config := Cfg Sym Bool
abbrev step := machine.step

theorem halting_instruction (c : Config) :
    step c = none ↔ c.state = true ∧ c.tape.read = e := by
  rcases c with ⟨s, l, z, r⟩
  cases s <;> cases z <;> simp [step, Machine.step, Machine.tick, machine, table]

/-- Start in state 1, scanning the separator between the program and queue. -/
def start (program queue : List Sym) : Config :=
  ⟨true, (P :: P :: program).reverse, gt, queue ++ [e]⟩

end UTMs.Grill13

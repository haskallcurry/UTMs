module

public import UTMs.Machine
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.DeriveFintype

/-!
# Four working states and five symbols

The starting point is a9lim's toggle layout and System Z in
https://github.com/a9lim/utmost/blob/04c93310501408ea6fff16cebfb2d1b1e67461bf/universality/grill/system-4x5.md.
Compared with T45a', the turn on the left starts with carry one and
the two append operations have exchanged their outputs. The turn also
routes a failed dequeue to the unique undefined instruction.
-/

@[expose] public section

namespace UTMs.FourFive

inductive State
  | A | B | C | D
  deriving DecidableEq, Repr, Fintype

/-- In table notation the symbols are 0, 1, 2, 3, 4 in this order. -/
inductive Sym
  | blank | low (bit : Bool) | high (bit : Bool)
  deriving DecidableEq, Repr, Fintype

open State Sym Dir

theorem dimensions : Fintype.card State = 4 ∧ Fintype.card Sym = 5 := by decide

def table : State → Sym → Instr Sym State
  | A, blank => ⟨blank, right, some C⟩
  | A, low b => ⟨high b, left, some A⟩
  | A, high b => ⟨low b, left, some A⟩
  | B, blank => ⟨low true, left, some A⟩
  | B, low b => ⟨high b, right, some B⟩
  | B, high false => ⟨low false, right, some B⟩
  | B, high true => ⟨low true, right, some C⟩
  | C, blank => ⟨blank, right, none⟩
  | C, low b => ⟨high b, right, some D⟩
  | C, high false => ⟨low true, right, some C⟩
  | C, high true => ⟨low false, right, some B⟩
  | D, blank => ⟨low false, left, some A⟩
  | D, low b => ⟨high b, right, some D⟩
  | D, high false => ⟨high false, right, some A⟩
  | D, high true => ⟨high false, left, some A⟩

def machine : Machine Sym State := ⟨blank, table⟩
abbrev Config := Cfg Sym State
abbrev step := machine.step

theorem halting_instruction (c : Config) :
    step c = none ↔ c.state = C ∧ c.tape.read = blank := by
  rcases c with ⟨q, l, z, r⟩
  cases q <;> cases z <;> simp [step, Machine.step, Machine.tick, machine, table]
  all_goals cases ‹Bool› <;> decide

def fwd (q : State) (l r : List Sym) : Config := ⟨q, Tape.atRight blank l r⟩
def back (l r : List Sym) : Config := ⟨A, Tape.atLeft blank l r⟩

/-- The head starts on the blank immediately to the left of the word. -/
def start (w : List Sym) := back [] w

end UTMs.FourFive

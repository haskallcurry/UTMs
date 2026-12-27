module

public import UTMs.Simulation

/-!
# Single-tape machines

The two lists store the strictly left and right halves in order of increasing
distance from the head. Beyond each list the tape is uniformly blank. No
normalization is needed, so the lists may have trailing blanks.
-/

@[expose] public section

namespace UTMs

inductive Dir
  | left | right
  deriving DecidableEq, Repr

structure Tape (Γ : Type) where
  left : List Γ
  read : Γ
  right : List Γ
  deriving DecidableEq, Repr

structure Cfg (Γ Q : Type) where
  state : Q
  tape : Tape Γ
  deriving DecidableEq, Repr

variable {Γ Q : Type}

/-- Read the first cell to the right of a cut, supplying a blank if necessary. -/
def Tape.atRight (blank : Γ) (l r : List Γ) : Tape Γ :=
  ⟨l, r.headD blank, r.tail⟩

/-- Read the first cell to the left of a cut. -/
def Tape.atLeft (blank : Γ) (l r : List Γ) : Tape Γ :=
  ⟨l.tail, l.headD blank, r⟩

def Tape.move (blank : Γ) (t : Tape Γ) (w : Γ) : Dir → Tape Γ
  | .left => atLeft blank t.left (w :: t.right)
  | .right => atRight blank (w :: t.left) t.right

/-- An instruction writes, moves and either continues in a working state or halts. -/
structure Instr (Γ Q : Type) where
  write : Γ
  move : Dir
  next : Option Q
  deriving DecidableEq, Repr

structure Machine (Γ Q : Type) where
  blank : Γ
  table : Q → Γ → Instr Γ Q

/-- Includes the final write and move even for a halting instruction. -/
def Machine.tick (M : Machine Γ Q) (c : Cfg Γ Q) : Cfg Γ (Option Q) :=
  let i := M.table c.state c.tape.read
  ⟨i.next, c.tape.move M.blank i.write i.move⟩

/-- The state transition system on running configurations. -/
def Machine.step (M : Machine Γ Q) (c : Cfg Γ Q) : Option (Cfg Γ Q) :=
  let c' := M.tick c
  c'.state.map (fun q => ⟨q, c'.tape⟩)

end UTMs

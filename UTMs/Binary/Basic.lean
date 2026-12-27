module

public import UTMs.Machine

/-!
# Finite binary Turing machines

The source model has a partial transition table. Defined instructions write a
bit, move one cell and enter a new state. An undefined instruction halts.
The blank is zero on both sides. The initial head position and state are arbitrary.
-/

@[expose] public section

namespace UTMs.Binary

/-- A defined instruction of a binary machine. -/
structure Action (Q : Type) where
  write : Bool
  move : Dir
  next : Q
  deriving DecidableEq, Repr

structure Machine (Q : Type) where
  states : List Q
  covers : ∀ q, q ∈ states
  table : Q → Bool → Option (Action Q)

abbrev Config (Q : Type) := Cfg Bool Q

variable {Q : Type}

def execute (t : Tape Bool) (a : Action Q) : Config Q :=
  ⟨a.next, t.move false a.write a.move⟩

def Machine.fetch (M : Machine Q) (c : Config Q) := M.table c.state c.tape.read

def Machine.step (M : Machine Q) (c : Config Q) : Option (Config Q) :=
  (M.fetch c).map (execute c.tape)

/-- A finite word to the right of the initial head, including the scanned cell. -/
def input (q : Q) (w : List Bool) : Config Q := ⟨q, Tape.atRight false [] w⟩

/-- Value of a stack, with the cell nearest the head least significant. -/
def number : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * number bs + b.toNat

end UTMs.Binary

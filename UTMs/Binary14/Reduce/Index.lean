module

public import UTMs.Binary14.Readback.Frame

/-!
# Indexing the decision alphabet

Scanning the controller's entire alphabet for each edge of the
reachability graph is expensive. Compute a candidate address and check
the label there in constant time. The ordinary index is a fallback.
Only the numbering changes. The packet transitions are identical.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce.Decision

open List Parity
open Poly (Token Value Cell target)

def position : Position → ℕ
  | .scan i => i
  | .wait b i => 4+5*b.toNat+i
  | .trim b p i => 14+5*(2*b.toNat+p.toNat)+i
  | .grow b p k i => 34+28*(2*b.toNat+p.toNat)+7*k.val+i

def stage : Poly.Stage → ℕ
  | .check => 0
  | .choose => 1
  | .count => 2
  | .pop => 3
  | .push => 4

def value : Value → ℕ
  | .spent => 0
  | .bit .left x => 1+x.toNat
  | .bit .right x => 3+x.toNat

def cell : Cell → ℕ
  | .timer b => b.toNat
  | .record r => 2+4*value r.data+2*r.pick.toNat+r.size.toNat

variable {Q : Type} (M : Binary.Machine Q)

def lookup (names : Array (Letter (Poly.Control Q) Cell)) : ℕ → Option (Token Q) :=
  let pos := Gate.positions.toArray
  fun i =>
    if i < 2 then some (.drain (i == 1))
    else do
      let x ← names[(i-2)/146]?
      let y ← pos[(i-2)%146]?
      return .live x y

theorem lookup_eq : lookup (target M).letters.toArray = (target M).label := by
  funext i
  simp [lookup,Gate.label]

variable [DecidableEq Q]

def controlId (s : Poly.Control Q) := 5*(2*M.states.idxOf s.state+s.read.toNat)+stage s.stage

def address : Token Q → ℕ
  | .drain d => d.toNat
  | .live (.head s b) pos => 2+146*(24*controlId M s+b.toNat)+position pos
  | .live (.body s x) pos => 2+146*(24*controlId M s+2+cell x)+position pos

def reindex {α : Type} [DecidableEq α] (T : Compact.Rules α)
    (read : ℕ → Option α) (h : read = T.label) (estimate : α → ℕ) : Compact.Rules α where
  size := T.size
  number x :=
    let i := estimate x
    if i < T.size ∧ read i = some x then i else T.number x
  label := read
  bound := by
    intro x
    dsimp only
    split
    · exact And.left ‹_›
    · exact T.bound _
  recover := by
    intro x
    dsimp only
    split
    · exact And.right ‹_›
    · rw [h,T.recover]
  move := T.move
  write := T.write

def table : Compact.Rules (Token Q) :=
  reindex (target M).rules (lookup (target M).letters.toArray) (lookup_eq M) (address M)

theorem tick_eq : (table M).tick = (target M).rules.tick := rfl
theorem depth_eq : (table M).depth = (target M).rules.depth := rfl

end UTMs.Binary14.Reduce.Decision

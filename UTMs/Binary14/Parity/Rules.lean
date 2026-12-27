module

public import UTMs.Binary14.Parity.Machine

/-!
# Slot instructions

Counter positions 0 and 2 carry a Boolean. Two increments toggle it.
Four decrements drop exactly one slot. Four increments duplicate one.
The intermediate positions are used only inside a single group.
-/

@[expose] public section

namespace UTMs.Binary14.Parity

open Counter (Shift)

variable {α : Type}

def Output.split : Output α → Bool
  | .two _ _ => true
  | _ => false

def Output.letters : Output α → List α
  | .one x => [x]
  | .two x y => [x,y]
  | .finish _ => []

namespace Gate

open Slot Position

def over (b x : Bool) := b && x

/-- Decide which positions move the counter. -/
def change (bit : Bool) (out : Bool → Bool → Output α) : Position → Shift
  | .scan i => if bit && decide (2 ≤ i.val) then .up else .same
  | .wait .. => .same
  | .trim b _ i => if over b bit && decide (i.val < 4) then .down else .same
  | .grow b p _ i => if (out b p).split && decide (i.val < 4) then .up else .same

def place (x : α) (j : ℕ) := live x (scan ⟨j%4, Nat.mod_lt _ (by decide)⟩)

def release (v : Output α) (j : ℕ) : Slot α :=
  match v with
  | .one x => place x j
  | .two x y => place (if j < 4 then x else y) j
  | .finish _ => drain false

/-- Keep the output implicit during growth. The current letter and
the two parity bits suffice to recompute it on each pass. -/
def expand (x : α) (v : Output α) (b p : Bool) (k : Fin 4) (i : Fin 7) (t : ℕ) :=
  let j := i.val + (v.split && decide (4 ≤ i.val+2*p.toNat)).toNat + t
  if h : k.val+1 < 4 then live x (.grow b p ⟨k.val+1,h⟩ ⟨j%7,Nat.mod_lt _ (by decide)⟩)
  else release v j

def dispatch (x : α) (v : Output α) (b p : Bool) (j : ℕ) : Slot α :=
  match v with
  | .finish d => drain (d && j == 0)
  | _ => live x (.grow b p 0 ⟨j%7,Nat.mod_lt _ (by decide)⟩)

/-- q is the position on entry to this slot. t chooses which output
of a forward wrap is being written. -/
def send (x : α) (bit : Bool) (out : Bool → Bool → Output α) :
    Position → ℕ → ℕ → Slot α
  | .scan i, q, t =>
    let before := if bit && i.val == 3 then (q+3)%4 else q
    live x (.wait (decide (2 ≤ before)) ⟨(i.val+t)%5,Nat.mod_lt _ (by decide)⟩)
  | .wait b i, q, _ => live x (.trim b (decide (2 ≤ q)) i)
  | .trim b p i, _, _ =>
    let j := i.val - (over b bit && decide (2*p.toNat < i.val)).toNat
    dispatch x (out b p) b p j
  | .grow b p k i, _, t => expand x (out b p) b p k i t

variable (G : Gate α)

def move : Slot α → Shift
  | .drain d => if d then .same else .down
  | .live x s => change (G.signal x) (G.emit x) s

def write : Slot α → ℕ → ℕ → Slot α
  | .drain _ => fun _ _ => drain false
  | .live x s => send x (G.signal x) (G.emit x) s

def rules [DecidableEq α] : Compact.Rules (Slot α) where
  size := 2 + 146*G.letters.length
  number := G.number
  label := G.label
  bound := G.number_lt
  recover := G.recover
  move := G.move
  write := G.write

end Gate

end UTMs.Binary14.Parity

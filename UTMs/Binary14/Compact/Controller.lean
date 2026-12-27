module

public import UTMs.Binary14.Compact.Table
public import UTMs.Binary14.Result.Universal

/-!
# Five passes with a four-position counter

Each letter has 21 possible packet tags. A tag can serve two roles
when one role always sees an even counter and the other an odd one.
The first pass starts with four or five packets. The second pass
exchanges these sizes, making the cost of the two passes exactly nine.
The last three passes have sizes five, six and seven.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List
open Counter (Shift)
open Result (Entry leftChild rightChild)

inductive Atom (α : Type)
  | cell (letter : α) (tag : Fin 21)
  | delay (n : Fin 5)
  deriving DecidableEq, Repr

open Atom

instance {α : Type} : Inhabited (Atom α) := ⟨.delay 0⟩

def phase (b : Bool) : ℕ := if b then 2 else 0

theorem phase_lt (b : Bool) : phase b < 4 := by cases b <;> decide

variable {α : Type}

def first (e : Entry α) : List (Atom α) :=
  let c := cell e.letter
  if e.long then [c 5, c 5, c 7, c 6, c 6]
  else [c (if e.marked then 4 else 0), c 1, c 2, c 3]

def second (e : Entry α) : List (Atom α) :=
  let c := cell e.letter
  if e.long then [c 11, c 11, c 12, c 12]
  else [c 8, c 9, c 8, c 10, c 10]

def third (x : α) : List (Atom α) :=
  let c := cell x
  [c 13, c 7, c 13, c 14, c 14]

def fourth (x : α) : List (Atom α) :=
  let c := cell x
  [c 15, c 8, c 9, c 15, c 16, c 16]

def fifth (x : α) : List (Atom α) :=
  let c := cell x
  [c 17, c 10, c 17, c 18, c 18, c 19, c 20]

/-- Short blocks always increment four times, except at a stop.
Long blocks decrement four times. -/
def change (stop width : Bool) : ℕ → Shift
  | 0 | 4 => if stop then .same else .up
  | 5 | 6 => .down
  | 7 | 8 | 9 | 10 => .same
  | 20 => if width then .up else .down
  | _ => .up

/-- Each branch is only used for as many outputs as the wrap allows.
The final pass selects children from one of the two phase rules. -/
def send (x : α) (stop : Bool) (a b : Bool → Entry α) (i q t : ℕ) : Atom α :=
  let c := cell x
  let l := fun p j => (first (a p))[j]?.getD (.delay 0)
  let r := fun p j => (first (b p))[j]?.getD (.delay 0)
  match i with
  | 0 | 4 =>
    if stop then delay (if q = 0 then 4 else 3)
    else if q%2 = 0 then c 8
    else delay (if i = 4 ∧ t = 0 then 2 else 0)
  | 1 => if q%2 = 0 then delay 0 else c (if t = 0 then 9 else 8)
  | 2 => if q%2 = 1 then delay 0 else c (if q = 0 then 10 else 8)
  | 3 => if q%2 = 0 then delay 0 else c 10
  | 5 => c 11
  | 6 => c 12
  | 7 => c (if q = 0 then 12 else if q = 2 then 11 else 8)
  | 8 => c (if q%2 = 0 then 13 else 10)
  | 9 => c (if q%2 = 0 then 7 else 17)
  | 10 => if q%2 = 0 then c 14 else l (q == 3) 1
  | 11 => c (if q%2 = 1 ∧ t = 0 then 7 else 13)
  | 12 => c (if q = 2 then 13 else 14)
  | 13 => c (if q%2 = 1 ∧ t = 0 then 9 else 15)
  | 14 => c (if q = 2 then 15 else 16)
  | 15 => c (if q%2 = 0 then 17 else 18)
  | 16 => c (if q = 2 then 18 else if q = 1 ∨ t = 1 then 20 else 19)
  | 17 => l (2 ≤ q) (if q%2 = 0 then 0 else 2+t)
  | 18 =>
    match q with
    | 0 => r true 0
    | 1 => r true 1
    | 2 => l false 3
    | _ => r false t
  | 19 => r (q == 2) 2
  | _ => r (q == 3) (3+t)

variable (G : Genera.Grammar α) (mark : α → Bool)

def label (i : ℕ) : Option (Atom α) :=
  if h : i < 5 then some (.delay ⟨i,h⟩)
  else G.letters[(i-5)/21]?.map fun x => .cell x ⟨(i-5)%21, Nat.mod_lt _ (by decide)⟩

variable [DecidableEq α]

def number : Atom α → ℕ
  | .delay n => n
  | .cell x i => 5 + 21*G.letters.idxOf x + i

theorem number_lt (z : Atom α) : number G z < 5 + 21*G.letters.length := by
  cases z with
  | delay n => rw [number]; omega
  | cell x i =>
    have := idxOf_lt_length_iff.mpr (G.covers x)
    rw [number]; omega

theorem label_number (z : Atom α) : label G (number G z) = some z := by
  cases z with
  | delay n => rw [number, label, dite_eq_left n.isLt]
  | cell x i =>
    have he := getElem?_idxOf (G.covers x)
    rw [number, label, dite_eq_right (by omega),
      show (5+21*G.letters.idxOf x+i.val-5)/21 = G.letters.idxOf x by omega, he, Option.map_some]
    congr 2
    exact Fin.ext (by simp only; omega)

def move : Atom α → Shift
  | .delay n => if n.val = 0 then .down else .same
  | .cell x i => change (x == G.stop) (G.width x) i

def write : Atom α → ℕ → ℕ → Atom α
  | .delay n, _, _ => .delay ⟨n.val-1, by omega⟩
  | .cell x i, q, t => send x (x == G.stop) (fun p => leftChild G mark p x)
      (fun p => rightChild G p x) i q t

def rules : Rules (Atom α) where
  size := 5 + 21*G.letters.length
  number := number G
  label := label G
  bound := number_lt G
  recover := label_number G
  move := move G
  write := write G mark

end UTMs.Binary14.Compact

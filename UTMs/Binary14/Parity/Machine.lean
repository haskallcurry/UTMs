module

public import UTMs.Binary14.Compact.Pass

/-!
# A parity scan on the four-position queue machine

A scan reads a bit from each letter. The letter can use both the parity
of all previous bits and the parity of the whole row. It can write one
or two new letters. A stopping scan instead turns the row into a finite
countdown. The input and output packets use the compact binary program.
-/

@[expose] public section

namespace UTMs.Binary14.Parity

open List

inductive Output (α : Type)
  | one (x : α)
  | two (x y : α)
  | finish (extra : Bool)
  deriving DecidableEq, Repr

structure Gate (α : Type) where
  letters : List α
  covers : ∀ x, x ∈ letters
  signal : α → Bool
  emit : α → Bool → Bool → Output α

/-- Each slot knows its position within its group. The first pass has
four slots. A wrap can add one. The next two passes broadcast the final
parity and remove the additional slots. The last four passes produce
one or two groups of four. -/
inductive Position
  | scan (i : Fin 4)
  | wait (prior : Bool) (i : Fin 5)
  | trim (prior total : Bool) (i : Fin 5)
  | grow (prior total : Bool) (stage : Fin 4) (i : Fin 7)
  deriving DecidableEq, Repr

inductive Slot (α : Type)
  | live (x : α) (pos : Position)
  | drain (extra : Bool)
  deriving DecidableEq, Repr

namespace Gate

open Position Slot

def both := [false,true]

def positions :=
  (finRange 4).map scan ++
  both.flatMap (fun b => (finRange 5).map (wait b)) ++
  both.flatMap (fun b => both.flatMap fun p => (finRange 5).map (trim b p)) ++
  both.flatMap (fun b => both.flatMap fun p =>
    (finRange 4).flatMap fun k => (finRange 7).map (grow b p k))

theorem positions_size : positions.length = 146 := by decide +kernel

theorem positions_all (a : Position) : a ∈ positions := by
  have two (b : Bool) : b ∈ both := by cases b <;> decide
  cases a <;> simp only [positions,mem_append,mem_flatMap,mem_map]
  case scan i => exact .inl (.inl (.inl ⟨i,mem_finRange _,rfl⟩))
  case wait b i => exact .inl (.inl (.inr ⟨b,two _,i,mem_finRange _,rfl⟩))
  case trim b p i => exact .inl (.inr ⟨b,two _,p,two _,i,mem_finRange _,rfl⟩)
  case grow b p k i => exact .inr ⟨b,two _,p,two _,k,mem_finRange _,i,mem_finRange _,rfl⟩

variable {α : Type} (G : Gate α)

/-- The index of a slot needs one letter and a constant number of flags. -/
def label (i : ℕ) : Option (Slot α) :=
  if i < 2 then some (.drain (i == 1))
  else do
    let x ← G.letters[(i-2)/146]?
    let s ← positions[(i-2)%146]?
    return .live x s

variable [DecidableEq α]

def number : Slot α → ℕ
  | .drain d => d.toNat
  | .live x pos => 2 + 146*G.letters.idxOf x + positions.idxOf pos

theorem number_lt (x : Slot α) : G.number x < 2 + 146*G.letters.length := by
  cases x with
  | drain b => rw [number]; have := Bool.toNat_le b; omega
  | live a s =>
    have := idxOf_lt_length_iff.mpr (G.covers a)
    have h := idxOf_lt_length_iff.mpr (positions_all s)
    rw [positions_size] at h
    rw [number]
    omega

theorem recover (x : Slot α) : G.label (G.number x) = some x := by
  cases x with
  | drain b => cases b <;> rfl
  | live a s =>
    have h := idxOf_lt_length_iff.mpr (positions_all s)
    rw [positions_size] at h
    rw [number,label,ite_eq_right (by omega)]
    rw [show (2 + 146*G.letters.idxOf a + positions.idxOf s-2)/146 = G.letters.idxOf a by omega,
      show (2 + 146*G.letters.idxOf a + positions.idxOf s-2)%146 = positions.idxOf s by omega,
      getElem?_idxOf (G.covers a),getElem?_idxOf (positions_all s)]
    rfl

end Gate

end UTMs.Binary14.Parity

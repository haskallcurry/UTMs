module

public import UTMs.Binary14.Observe.Packets

/-!
# Recovering the state, the scanned bit and both half tapes

At a source step boundary the first packet of each block carries the
letter. Erasing dummy letters exposes the state header, the two unary
stack lengths and the trailer. The counter encodes the scanned bit.
-/

@[expose] public section

namespace UTMs.Binary14.Observe

open List Result Binary.Letter Binary.Kind

/-- State, left stack, scanned bit and right stack, in that order. -/
abbrev View (Q : Type) := Q × ℕ × Bool × ℕ

variable {Q : Type}

def view (c : Binary.Config Q) : View Q :=
  (c.state, Binary.number c.tape.left, c.tape.read, Binary.number c.tape.right)

/-- Every bit of a half tape can be recovered, with implicit zero padding. -/
theorem stack_bit (xs : List Bool) (i : ℕ) :
    (Binary.number xs).testBit i = xs[i]?.getD false := by
  induction xs generalizing i with
  | nil => exact Nat.zero_testBit i
  | cons b xs ih =>
    rw [show Binary.number (b :: xs) = Nat.bit b (Binary.number xs) by cases b <;> rfl]
    cases i with
    | zero => exact Nat.testBit_bit_zero _ _
    | succ i => rw [Nat.testBit_bit_succ, getElem?_cons_succ, ih]

variable {α : Type}

def firstLetter : Item α → Option α
  | .small e false j => if j.val = 0 then some e.letter else none
  | _ => none

theorem first_block (e : Entry α) : (block false e).filterMap firstLetter = [e.letter] := by
  have he : size (mode false e.long) = (17 + e.long.toNat) + 1 := by rw [size_first]; omega
  rw [block, he, range_succ_eq_map, map_cons, filterMap_cons_some (by rfl)]
  have hn : ((map Nat.succ (range (17 + e.long.toNat))).map (small e false)).filterMap
      firstLetter = [] := by
    rw [filterMap_map, filterMap_map, filterMap_eq_nil_iff]
    intro i hi
    have hu := mem_range.mp hi
    have := Bool.toNat_le e.long
    simp [small, smallIndex, firstLetter, Nat.mod_eq_of_lt (show i.succ < 19 by omega)]
  rw [hn]

theorem first_row (es : List (Entry α)) : (row es).filterMap firstLetter = letters es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [row, flatMap_cons, filterMap_append, first_block, ← row, ih]
    rfl

def onLeft : Binary.Letter Q → Bool
  | broadcast _ L => true
  | _ => false

def summary (b : Bool) : List (Binary.Letter Q) → Option (View Q)
  | broadcast q header :: xs => some (q, (xs.filter onLeft).length, b, (xs.filter mark).length)
  | _ => none

def source (c : Counter.Cfg (Item (Binary.Letter Q))) :=
  summary (c.pos == 9) (Binary.clean (c.data.filterMap firstLetter))

theorem source_eq {c : Binary.Config Q} {es : Entries Q} (h : Ready c es) :
    source (state c.tape.read es) = some (view c) := by
  rw [source, state]
  dsimp only
  rw [first_row, h.clean_eq]
  simp [view, summary, Binary.middle, Binary.cells, onLeft, mark, filter_replicate, Expansion.phase]
  cases c.tape.read <;> rfl

end UTMs.Binary14.Observe

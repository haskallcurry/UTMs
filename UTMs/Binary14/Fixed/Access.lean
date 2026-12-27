module

public import UTMs.Binary14.Fixed.Halting
public import UTMs.Binary14.Access.Input

/-!
# Inspecting the three fixed words without materializing them

The left stack is already given by its numerical value k. In
particular, constructing the view never makes a list of k elements.
-/

@[expose] public section

namespace UTMs.Binary14.Fixed

open Access Access.View Binary.Letter

def packetRow (k : ℕ) : View (Label Q) :=
  let v := one (broadcast none .header) ++ fill k (broadcast none .L) ++ one (broadcast none .trailer)
  v.expand 18 smallBlock

theorem packetRow_exact (xs : List Bool) :
    (packetRow (Binary.number xs)).Represents (Result.row (Result.Repeat.entries (load xs))) := by
  rw [Result.Repeat.entries, Result.row, List.flatMap_map]
  have he := ((single (broadcast (none : Q) .header)).append
    (filled (Binary.number xs) (broadcast none .L))).append (single (broadcast none .trailer))
  simp only [load, Binary.middle, Binary.cells, Binary.number, List.replicate_zero, List.append_nil]
  exact he.expand small_exact (fun _ => rfl)

def reader (k : ℕ) (idx : Label Q → ℕ) : Input :=
  let T := Result.target source
  let address := if checkIndex idx 0 T.letters then idx else T.number
  fromPackets T address (k+2) 0 (packetRow k) (Expansion.phase true)

theorem reader_exact (k : ℕ) (idx : Label Q → ℕ) :
    (reader k idx).tape.Represents (input k) := by
  let T := Result.target source
  have ha : (if checkIndex idx 0 T.letters then idx else T.number) = T.number := by
    split
    · exact checked_index _ _ (by assumption)
    · rfl
  have hv := fromPackets_exact T (packetRow_exact (bits k)) (k+2) 0 (Expansion.phase true)
  rw [number_bits] at hv
  have hw := load_word (bits k)
  rw [number_bits] at hw
  rw [← hw, reader]
  dsimp only
  rw [ha]
  exact hv

private theorem total_eq {s : Input} {xs : List Bool} (h : s.tape.Represents xs)
    {n : ℕ} (hn : xs.length = n) : s.total = n := h.length.symm.trans hn

private theorem cell_eq {s : Input} {xs : List Bool} (h : s.tape.Represents xs) (i : ℤ) :
    s.cell i = if i < 0 then false else xs[i.toNat]?.getD false := by
  rw [Input.cell, h.cell]

theorem reader_length (k : ℕ) (idx : Label Q → ℕ) :
    (reader k idx).total = (721+324*k)*2^101 + 5 :=
  total_eq (reader_exact k idx) (input_length k)

theorem reader_cell (k : ℕ) (idx : Label Q → ℕ) (i : ℤ) :
    (reader k idx).cell i = if i < 0 then false else (input k)[i.toNat]?.getD false :=
  cell_eq (reader_exact k idx) i

/-- Start of the copy region. -/
def startCopies := 388*2^101 + 4

/-- First cell of the suffix, also the end of the copy region. -/
def startSuffix (k : ℕ) := startCopies + k*(324*2^101)

theorem startCopies_eq : startCopies = u.length := lengths.1.symm

theorem startSuffix_eq (k : ℕ) : startSuffix k = (u ++ copies k v).length := by
  rw [List.length_append, length_copies, lengths.2.1, ← startCopies_eq]
  rfl

end UTMs.Binary14.Fixed

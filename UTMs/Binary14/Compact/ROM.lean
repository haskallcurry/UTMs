module

public import UTMs.Binary14.Compact.Commands
public import UTMs.Binary14.Compact.Input

/-!
# A packed implementation of the lookup program

Only the short lists of column signals are evaluated as lists. All
long strings, including the program itself, are built as integers.
-/

@[expose] public section

namespace UTMs.Binary14.Compact.Rules

open List

variable {α : Type} (T : Rules α)

def sheetBits (l i : ℕ) := Buffer.patternBits T.s (T.fill l) (T.bits l i)

theorem sheetBits_ok (l i : ℕ) : Printed (T.sheetBits l i) (T.sheet l i) :=
  Buffer.patternBits_ok _ _ _

def pressBits (l j : ℕ) :=
  Buffer.collect (T.sheetBits l) (16*j) 16 ++ Buffer.blank (T.width-8*T.s-16*(T.s+2))

theorem pressBits_ok (l j : ℕ) : Printed (T.pressBits l j) (T.press l j) :=
  (Printed.collect (T.sheetBits_ok l) _ _).app (Buffer.blank_ok _)

def restBits (l i n : ℕ) :=
  Buffer.collect (fun j => Buffer.blank (8*T.s) ++ T.pressBits l j) i n

theorem restBits_ok (l i n : ℕ) : Printed (T.restBits l i n) (T.rest l i n) :=
  Printed.collect (fun j => (Buffer.blank_ok _).app (T.pressBits_ok l j)) i n

def leadBits (g : ℕ) (p : Buffer) :=
  Buffer.blank (2*offset T.k g) ++ p ++ Buffer.blank (8*T.s - 2*offset T.k g - 2*slots T.k g)

theorem leadBits_ok (g : ℕ) {p : Buffer} {w : Bits} (hp : Printed p w) :
    Printed (T.leadBits g p) (T.lead g w) :=
  ((Buffer.blank_ok _).app hp).app (Buffer.blank_ok _)

def groupBits (g : ℕ) :=
  if g < 7 then T.leadBits g (T.ctlBits g) ++ T.pressBits g 0 ++ T.restBits g 1 (T.u-1)
  else T.leadBits 7 (T.ctlBits g) ++ Buffer.blank (T.width*T.u-8*T.s)

theorem groupBits_ok (g : ℕ) : Printed (T.groupBits g) (T.groupProg g) := by
  rw [groupBits, groupProg]
  split
  · exact ((T.leadBits_ok g (T.ctlBits_ok g)).app (T.pressBits_ok g 0)).app (T.restBits_ok g 1 _)
  · exact (T.leadBits_ok 7 (T.ctlBits_ok g)).app (Buffer.blank_ok _)

def rawBits :=
  Buffer.blank T.before ++ Buffer.collect T.groupBits 0 8 ++ Buffer.blank (5*T.h)

theorem rawBits_ok : Printed T.rawBits T.program := by
  have hp := Printed.collect T.groupBits_ok 0 8
  rw [← range_eq_range'] at hp
  exact ((Buffer.blank_ok _).app hp).app (Buffer.blank_ok _)

def rom := T.rawBits.encodePairs T.depth

theorem rom_ok [Nonempty α] : T.rom.Holds (pairs T.storeWord) := by
  obtain ⟨x⟩ := ‹Nonempty α›
  exact Buffer.Holds.encodePairs T.rawBits_ok (T.program_length x)

end UTMs.Binary14.Compact.Rules

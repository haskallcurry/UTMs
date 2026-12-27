module

public import UTMs.Binary14.Dense.Frame
public import UTMs.Binary14.Compact.Commands

/-!
# Packed program writer

Concatenate the many short printer instructions in a balanced tree.
Long control runs and the two margins never expand to lists of cells.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact

def Stroke.encode (s : Stroke) := Buffer.run (2*s.high) ++ Buffer.run s.low

theorem Stroke.encode_ok (s : Stroke) : Printed s.encode s.cmd :=
  (Buffer.run_ok _).app (Buffer.run_ok _)

def letters (ps : List Stroke) :=
  let v := ps.toArray
  Buffer.collect (fun i => (v[i]?.getD default).encode) 0 ps.length

theorem letters_ok (ps : List Stroke) : Printed (letters ps) (ps.flatMap Stroke.cmd) := by
  let f (i : ℕ) := ps.toArray[i]?.getD default
  have he : (range' 0 ps.length).map f = ps := by
    refine ext_getElem (by simp) ?_
    intro i _ hi
    simp [f,getElem?_eq_getElem hi]
  have h := Printed.collect (fun i => (f i).encode_ok) 0 ps.length
  have hw : (range' 0 ps.length).flatMap (fun i => (f i).cmd) = ps.flatMap Stroke.cmd := by
    simpa only [flatMap_map] using congrArg (flatMap Stroke.cmd) he
  rw [hw] at h
  exact h

def controlBits (n : ℕ) (ps : List Stroke) :=
  Buffer.join (fun s => s.encode ++ Buffer.blank (n-1)) ps

theorem controlBits_ok (n : ℕ) (ps : List Stroke) : Printed (controlBits n ps) (scan n ps) := by
  induction ps with
  | nil => exact Buffer.nil_ok
  | cons s ps ih => exact (s.encode_ok.app (Buffer.blank_ok _)).app ih

namespace Book

variable (B : Book)

def groupBits (g : ℕ) :=
  controlBits B.shape.n (B.shape.controls g) ++
    ((B.shape.fill g).encode ++ letters (B.blocks g)) ++ Buffer.blank B.last

theorem groupBits_ok (g : ℕ) : Printed (B.groupBits g) (B.group g) :=
  ((controlBits_ok _ _).app (((B.shape.fill g).encode_ok).app
    (letters_ok (B.blocks g)))).app (Buffer.blank_ok _)

def bits :=
  Buffer.blank B.shape.before ++ Buffer.collect B.groupBits 0 8 ++ Buffer.blank (5*B.shape.h)

theorem bits_ok : Printed B.bits B.program := by
  have h := Printed.collect B.groupBits_ok 0 8
  rw [← range_eq_range'] at h
  exact ((Buffer.blank_ok _).app h).app (Buffer.blank_ok _)

def rom := B.bits.encodePairs B.shape.depth

end Book

variable {α : Type} [Nonempty α] (T : Rules α)

theorem rom_ok : (book T).rom.Holds (pairs (frame T).storeWord) := by
  obtain ⟨x⟩ := ‹Nonempty α›
  exact Buffer.Holds.encodePairs (book T).bits_ok ((frame T).program_length x)

end UTMs.Binary14.Dense

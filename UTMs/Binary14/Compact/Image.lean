module

public import UTMs.Binary14.Compact.Data
public import UTMs.Binary14.Compact.Effective

/-!
# Compiling the two binary stacks without unary expansion
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List
open Result (entry initial initial_length)

variable {Q : Type}

def middleSize (c : Binary.Config Q) :=
  1 + Binary.number c.tape.left + Binary.number c.tape.right + 1

def letters (c : Binary.Config Q) := 2^Nat.clog 2 (middleSize c)

theorem middleSize_ok (c : Binary.Config Q) :
    middleSize c = (Binary.middle c).length := by
  simp [middleSize, Binary.middle, Binary.cells]
  omega

theorem letters_ok (c : Binary.Config Q) : letters c = (initial c).length := by
  rw [initial_length, letters, middleSize_ok]

variable [DecidableEq Q] (M : Binary.Machine Q)

def one (x : Binary.Letter Q) := (target M).packets (first (entry x))

theorem one_ok (x : Binary.Letter Q) : (one M x).Forms (encodeLetter M x) :=
  (target M).packets_ok _

theorem many_ok (n : ℕ) (x : Binary.Letter Q) :
    (Image.rep n (one M x)).Forms ((replicate n x).flatMap (encodeLetter M)) := by
  rw [List.flatMap_replicate]
  exact .rep _ (one_ok M _)

def mainData (c : Binary.Config Q) :=
  let f := Binary.Letter.broadcast c.state
  one M (f .header) ++ Image.rep (Binary.number c.tape.left) (one M (f .L)) ++
    Image.rep (Binary.number c.tape.right) (one M (f .R)) ++ one M (f .trailer)

theorem mainData_ok (c : Binary.Config Q) :
    (mainData M c).Forms ((Binary.middle c).flatMap (encodeLetter M)) := by
  simp only [Binary.middle, Binary.cells, flatMap_append, flatMap_cons, flatMap_nil, append_nil]
  exact (((one_ok M _).app (many_ok M _ _)).app (many_ok M _ _)).app (one_ok M _)

def allData (c : Binary.Config Q) :=
  mainData M c ++ Image.rep (letters c - middleSize c) (one M .dummy)

theorem allData_ok (c : Binary.Config Q) :
    (allData M c).Forms (physical ((row (initial c)).flatMap (target M).packet)) := by
  have hh := (mainData_ok M c).app (many_ok M (letters c - middleSize c) .dummy)
  rw [letters_ok, middleSize_ok, initial_length] at hh
  rw [allData, letters_ok, middleSize_ok, initial_length]
  convert hh using 1
  unfold encodeLetter
  simp only [row, initial, map_append, flatMap_append, flatMap_map, physical, flatMap_assoc]

def image (c : Binary.Config Q) :=
  let T := target M
  T.layoutImage (bias (2^T.scale) (letters c)) (phase c.tape.read) (allData M c)

theorem image_ok (c : Binary.Config Q) : (image M c).Forms (inputWord M c) := by
  rw [image, letters_ok]
  exact (target M).layoutImage_ok (allData_ok M c) _ _

end UTMs.Binary14.Compact

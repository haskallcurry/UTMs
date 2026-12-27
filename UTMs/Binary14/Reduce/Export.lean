module

public import UTMs.Binary14.Reduce.Numeric

/-!
# Streaming the reduced numerical input

The two unary stacks and their padding stay compressed into repeated
blocks. The file may contain up to seven right-hand blanks.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce.Numeric

open List StateTransition
open Compact (Atom Image Buffer target physical first letters middleSize)
open Result (entry initial initial_length)

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)
  (p : Plan (Atom (Binary.Letter Q)))

def literal (x : Binary.Letter Q) :=
  physical (((first (entry x)).map (p.project (target M))).flatMap (p.rules (target M)).packet)

def chunk (x : Binary.Letter Q) := p.data (target M) (first (entry x))

theorem chunk_ok (x : Binary.Letter Q) : (chunk M p x).Forms (literal M p x) :=
  p.data_ok (target M) (first (entry x))

/-- Stream two unary stacks using a fixed image for each type of letter. -/
def stackImage (emit : Binary.Letter Q → Image) (c : Binary.Config Q) :=
  let f := Binary.Letter.broadcast c.state
  emit (f .header) ++ Image.rep (Binary.number c.tape.left) (emit (f .L)) ++
    Image.rep (Binary.number c.tape.right) (emit (f .R)) ++ emit (f .trailer) ++
      Image.rep (letters c - middleSize c) (emit .dummy)

theorem stackImage_ok {emit : Binary.Letter Q → Image} (v : p.Label → List Bool)
    (h : ∀ x, (emit x).Forms (physical (((first (entry x)).map
      (p.project (target M))).flatMap v))) (c : Binary.Config Q) :
    (stackImage emit c).Forms (physical (((start c).data.map (p.project (target M))).flatMap v)) := by
  let f (x : Binary.Letter Q) := physical (((first (entry x)).map (p.project (target M))).flatMap v)
  have hc (n : ℕ) (x : Binary.Letter Q) :
      (Image.rep n (emit x)).Forms ((replicate n x).flatMap f) := by
    rw [flatMap_replicate]
    exact .rep _ (h _)
  let a := Binary.Letter.broadcast c.state
  have hm : (emit (a .header) ++ Image.rep (Binary.number c.tape.left) (emit (a .L)) ++
      Image.rep (Binary.number c.tape.right) (emit (a .R)) ++ emit (a .trailer)).Forms
      ((Binary.middle c).flatMap f) := by
    simp only [Binary.middle,Binary.cells,flatMap_append,flatMap_cons,flatMap_nil,append_nil]
    exact (((h _).app (hc _ _)).app (hc _ _)).app (h _)
  have hh := hm.app (hc (letters c - middleSize c) .dummy)
  rw [Compact.letters_ok,Compact.middleSize_ok,initial_length] at hh
  rw [stackImage,Compact.letters_ok,Compact.middleSize_ok,initial_length]
  convert hh using 1
  simp only [f,start,Compact.state,Compact.row,initial,map_append,flatMap_append,flatMap_map,
    physical,flatMap_assoc,map_flatMap]

variable (c : Binary.Config Q)

def body := stackImage (chunk M p) c

theorem body_ok : (body M p c).Forms
    (physical (((start c).data.map (p.project (target M))).flatMap (p.rules (target M)).packet)) :=
  stackImage_ok M p _ (chunk_ok M p) c

def file :=
  let S := p.rules (target M)
  S.layoutImage (Compact.bias (2^S.scale) (letters c)) (Compact.phase c.tape.read) (body M p c)

def image := file M (plan M) c

theorem image_ok : (image M c).Forms (word M c) :=
  (rules M).layoutImage_ok (body_ok M (plan M) c) _ _

def fileWord := Buffer.unpack (image M c).output

theorem exported : fileWord M c = word M c ++ replicate (Buffer.padding (cells M c)) false := by
  rw [fileWord,(image_ok M c).output,word_length]

theorem exported_size : (image M c).output.size = (cells M c+7)/8 := by
  have h := congrArg List.length (exported M c)
  rw [fileWord,Buffer.unpack_length,length_append,length_replicate,word_length,
    Buffer.padding] at h
  omega

theorem padding : Compact.Padding.More (Binary.input .L (word M c))
    (Binary.input .L (fileWord M c)) := by
  rw [exported]; exact Compact.Padding.start _ _ _

theorem file_universal (r : Route) :
    (eval r.tm.step (Binary.input .L (fileWord M c))).map
      (fun z => Compact.readGap (Result.gap z.tape)) = (eval M.step c).map Result.answer :=
  universal M c r (padding M c)

end UTMs.Binary14.Reduce.Numeric

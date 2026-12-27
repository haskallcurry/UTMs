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

theorem copies_ok (n : ℕ) (x : Binary.Letter Q) :
    (Image.rep n (chunk M p x)).Forms ((replicate n x).flatMap (literal M p)) := by
  rw [flatMap_replicate]
  exact .rep _ (chunk_ok M p _)

variable (c : Binary.Config Q)

def middleData :=
  let f := Binary.Letter.broadcast c.state
  let emit := chunk M p
  emit (f .header) ++ Image.rep (Binary.number c.tape.left) (emit (f .L)) ++
    Image.rep (Binary.number c.tape.right) (emit (f .R)) ++ emit (f .trailer)

theorem middleData_ok : (middleData M p c).Forms ((Binary.middle c).flatMap (literal M p)) := by
  simp only [Binary.middle,Binary.cells,flatMap_append,flatMap_cons,flatMap_nil,append_nil]
  exact (((chunk_ok M p _).app (copies_ok M p _ _)).app (copies_ok M p _ _)).app (chunk_ok M p _)

def body := middleData M p c ++ Image.rep (letters c - middleSize c) (chunk M p .dummy)

theorem body_ok : (body M p c).Forms
    (physical (((start c).data.map (p.project (target M))).flatMap (p.rules (target M)).packet)) := by
  have hh := (middleData_ok M p c).app (copies_ok M p (letters c - middleSize c) .dummy)
  rw [Compact.letters_ok,Compact.middleSize_ok,initial_length] at hh
  rw [body,Compact.letters_ok,Compact.middleSize_ok,initial_length]
  convert hh using 1
  unfold literal
  simp only [start,Compact.state,Compact.row,initial,map_append,flatMap_append,flatMap_map,
    physical,flatMap_assoc,map_flatMap]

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

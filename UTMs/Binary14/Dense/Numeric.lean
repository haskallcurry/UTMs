module

public import UTMs.Binary14.Dense.Packets
public import UTMs.Binary14.Reduce.Execute

/-!
# Numerical output on dense files

The program has its own scale. This determines the length of the
initial gap and the two unary stacks retain their original meanings.
They can be written by repeating four fixed packet images.
-/

@[expose] public section

namespace UTMs.Binary14.Dense.Numeric

open List StateTransition
open Compact (target Image Buffer physical readGap packetSteps gapSize totalD)
open Reduce.Numeric (plan rules certified active stackImage stackImage_ok)
open Result (entry answer initial_ready initial_length)

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

def layout := frame (rules M)
def offset := Compact.bias (2^(layout M).scale) (Compact.letters c)
def word := (layout M).input (offset M c) ((plan M).convert (target M) (Reduce.Numeric.start c))
def cells := Dense.length (layout M).scale (offset M c) (4*Compact.letters c) (Compact.phase c.tape.read)

theorem word_length : (word M c).length = cells M c := by
  have he : (Reduce.Numeric.start c).data.length = 4*(Result.initial c).length :=
    Compact.short_length (Compact.initial_short c)
  rw [word,layout,input_length,Reduce.Plan.convert,cells]
  simp only [length_map,he,Compact.letters_ok]
  rfl

theorem first_bit : (word M c).head? = some true := (layout M).first_bit _ _

def data (b : Book) :=
  stackImage (fun x => b.pack (((Compact.first (entry x)).map
    ((plan M).project (target M))).map (mark (rules M)))) c

def image :=
  let b := book (rules M)
  let g := Compact.bias (2^b.shape.scale) (Compact.letters c)
  b.layout g (Compact.phase c.tape.read) (data M c b)

theorem image_ok : (image M c).Forms (word M c) := by
  have hd : (data M c (book (rules M))).Forms (physical (((Reduce.Numeric.start c).data.map
      ((plan M).project (target M))).flatMap (frame (rules M)).packet)) :=
    stackImage_ok M (plan M) _ (fun _ => pack_ok (rules M) _) c
  exact layout_ok (rules M) hd (offset M c) (Compact.phase c.tape.read)

def file := Buffer.unpack (image M c).output

theorem exported : file M c = word M c ++ replicate (Buffer.padding (cells M c)) false :=
  by rw [file,(image_ok M c).output,word_length]

theorem exported_size : (image M c).output.size = (cells M c+7)/8 := by
  have h := congrArg List.length (exported M c)
  rw [file,Buffer.unpack_length,length_append,length_replicate,word_length,Buffer.padding] at h
  omega

theorem padding : Compact.Padding.More (Binary.input .L (word M c)) (Binary.input .L (file M c)) := by
  rw [exported]; exact Compact.Padding.start _ _ _

variable (r : Route)

theorem halts : Halts r.tm.step (Binary.input .L (file M c)) ↔ Halts M.step c := by
  refine ((certified M).binary_frame _ (active M c) (layout M) r (padding M c)).trans ?_
  exact (Compact.packet_simulation M).halts_iff ⟨_,initial_ready c,rfl⟩

theorem result {t : ℕ} {d : Binary.Config Q} (hr : runFor M.step t c = some d) (hd : M.step d = none) :
    let k := packetSteps (Compact.letters c) t (answer d)
    let s := (layout M).scale
    Reduce.Observed r (file M c) (gapSize s (Compact.letters c) k) (totalD s k) ∧
      readGap (gapSize s (Compact.letters c) k) = answer d := by
  obtain ⟨k,hk,he,hb⟩ := Compact.packet_count (initial_ready c) hr hd
  have hm := (certified M).measures_frame (offset M c) (active M c) (layout M) r hk (padding M c)
  dsimp only [packetSteps]
  rw [Compact.letters_ok,← he,Nat.add_sub_cancel]
  rw [offset,Compact.letters_ok] at hm
  exact ⟨hm,Compact.read_correct ⟨_,initial_length c⟩ rfl he hb⟩

theorem file_universal :
    (eval r.tm.step (Binary.input .L (file M c))).map (fun z => readGap (Result.gap z.tape)) =
      (eval M.step c).map answer := by
  by_cases hh : Halts M.step c
  · obtain ⟨d,hd⟩ := Part.dom_iff_mem.mp hh
    obtain ⟨hr,he⟩ := mem_eval.mp hd
    obtain ⟨t,ht⟩ := runFor_of_reaches hr
    obtain ⟨hg,hy⟩ := result M c r ht he
    have hu := congrArg (Part.map readGap) hg.1
    rw [Part.map_map,Part.map_some,hy] at hu
    rw [Part.eq_some_iff.mpr hd,Part.map_some]; exact hu
  · have hn := mt (halts M c r).mp hh
    rw [Part.eq_none_iff'.mpr hn,Part.eq_none_iff'.mpr hh,Part.map_none,Part.map_none]

end UTMs.Binary14.Dense.Numeric

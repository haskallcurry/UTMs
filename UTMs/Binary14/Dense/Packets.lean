module

public import UTMs.Binary14.Dense.Weight
public import UTMs.Binary14.Dense.Image
public import UTMs.Binary14.Reduce.Packets

/-!
# Executing dense packets

Compute the statistics of each class once, then use the same verified
reduced queue loop as for the original layout. A completed report also
covers the blank cells at the end of the last byte.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact
open Motion (Stats)
open Reduce (Plan Report)

variable {α : Type} (p : Plan α) (T : Rules α) (c : Counter.Cfg α) (g : ℕ)

def scores (b : Book) (timed : Bool) : Array Stats :=
  if timed then
    let weights := b.shape.score b.areas.get
    Array.ofFn (fun x : p.Label => weights (mark (p.rules T) x))
  else #[]

theorem scores_ok (timed : Bool) (ht : timed = true) (x : p.Label) :
    p.score (scores p T (book (p.rules T)) timed) x =
      Stats.ofBits (physical ((frame (p.rules T)).raw x)) := by
  simp only [Plan.score,scores,ht,↓reduceIte,Array.getElem?_ofFn,dite_eq_left x.isLt,
    Option.getD_some]
  exact Book.score_ok _ _

def time (b : Book) (a : Stats) :=
  let v := p.convert T c
  Motion.duration (2^b.shape.depth) g (payloadCells b.shape v.data.length v.pos)
    (zeroCount b (v.data.map (mark (p.rules T))) v.pos) a

theorem time_ok (a : Stats) :
    let P := frame (p.rules T)
    let w := P.payload (p.convert T c)
    time p T c g (book (p.rules T)) a =
      Motion.duration (2^P.depth) g w.length (w.count false) a := by
  dsimp only
  rw [cells_ok,zeros_ok]
  rfl

def packets (read : ℕ → ℕ) (fuel : ℕ) (timed : Bool) :=
  let b := book (p.rules T)
  p.runOn T c g read b.shape.scale (p.score (scores p T b timed)) (time p T c g b) fuel timed

variable {p T c} {roots : List α}

theorem correct (read : ℕ → ℕ) (h : p.Valid T roots) (hc : p.Active T c)
    {w : Bits} (hw : Padding.More
      (Binary.input .L ((frame (p.rules T)).input g (p.convert T c))) (Binary.input .L w))
    (hs : Plan.Ends T c) (fuel : ℕ) (timed : Bool) :
    Plan.Accurate T c read w fuel timed (packets p T c g read fuel timed) :=
  h.runOn_ok g read hc (frame (p.rules T)) hw hs fuel timed
    (scores_ok p T timed) (time_ok p T c g)

variable {β : Type} [Nonempty β] (R : Rules β)

theorem padding (v : Counter.Cfg β) :
    Padding.More (Binary.input .L ((frame R).input g v)) (Binary.input .L (fileWord R g v)) := by
  rw [exported]; exact Padding.start _ _ _

def length (s g m q : ℕ) := 2^(8+s+1) + g + 5 + 156*2^s*m + q*(39*2^s)

theorem input_length (v : Counter.Cfg β) :
    ((frame R).input g v).length = length (frame R).scale g v.data.length v.pos := by
  rw [Frame.input_length,cells,length,Frame.depth,Frame.unitSize]
  have h : 2*(39*(frame R).h) = 39*2^(frame R).scale := by rw [← (frame R).scale_eq]; omega
  rw [h]

theorem image_size {i : Image} {v : Counter.Cfg β} (h : i.Forms ((frame R).input g v)) :
    i.output.size = (length (frame R).scale g v.data.length v.pos+7)/8 := by
  have hh := congrArg List.length h.output
  rw [Buffer.unpack_length,length_append,length_replicate,input_length,Buffer.padding] at hh
  omega

end UTMs.Binary14.Dense

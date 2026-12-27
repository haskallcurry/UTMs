module

public import UTMs.Binary14.Dense.Shape

/-!
# Seven constant strips

A group consists of its signal planes followed by a zero interval.
Its zero interval has room for a fixed output and the entire printer
of a strip. Only the signal planes contribute ones to the price.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact

def Stroke.ink (ps : List Stroke) := (ps.map Stroke.high).sum

theorem Stroke.ink_ok (ps : List Stroke) : (Stroke.text ps).count true = Stroke.ink ps := by
  induction ps with
  | nil => rfl
  | cons s ps ih =>
    rw [text,flatMap_cons,← text,count_append,ih]
    simp [bits,count_replicate,ink]

/-- The printer needs the lengths and weights many times. Keep them
next to each strip so a size query never retraverses the strokes. -/
structure Piece where
  strokes : List Stroke
  size : ℕ
  ink : ℕ
  size_eq : size = strokes.length
  ink_eq : ink = Stroke.ink strokes

def Piece.ofList (ps : List Stroke) : Piece := ⟨ps,ps.length,Stroke.ink ps,rfl,rfl⟩

structure Book where
  last : ℕ
  matrix : Memo (Memo Piece)

namespace Book

variable (B : Book)

def piece (l g : ℕ) := (B.matrix.get l).get g
def body (l g : ℕ) := (B.piece l g).strokes

def size (l : ℕ) := 1 + ((range 8).map (fun g => (B.piece l g).size+1)).sum + 1
def ink (l : ℕ) := ((range 8).map (fun g => (B.piece l g).ink)).sum

def shape : Shape := ⟨B.last,(memo 7 B.size).get,((range 7).map B.ink).sum⟩

def part (l g : ℕ) := Stroke.text (B.body l g) ++ replicate (B.shape.guard g) false

def strip (l : ℕ) :=
  replicate B.shape.extra false ++ (range 8).flatMap (B.part l) ++ replicate B.last false

def stamps (l g : ℕ) := B.body l g ++ [Stroke.mk 0 (B.shape.guard g)]

def print (l : ℕ) :=
  [Stroke.mk 0 B.shape.extra] ++ (range 8).flatMap (B.stamps l) ++ [Stroke.mk 0 B.last]

theorem print_length {l : ℕ} (hl : l < 7) : (B.print l).length = B.shape.jobs l := by
  rw [print,length_append,length_append,length_flatMap,Shape.jobs,ite_eq_left hl]
  change 1 + _ + 1 = (memo 7 B.size).get l
  simp [size,stamps,memo_eq,Piece.size_eq,body]

theorem printed (l : ℕ) : Stroke.text (B.print l) = B.strip l := by
  have he (g : ℕ) : Stroke.text (B.stamps l g) = B.part l g := by
    rw [stamps,Stroke.text_append,part]
    simp [Stroke.text,Stroke.bits]
  have ha (xs : List ℕ) : Stroke.text (xs.flatMap (B.stamps l)) = xs.flatMap (B.part l) := by
    induction xs with
    | nil => rfl
    | cons g xs ih => rw [flatMap_cons,Stroke.text_append,he,ih,flatMap_cons]
  rw [print,Stroke.text_append,Stroke.text_append,ha,strip]
  simp [Stroke.text,Stroke.bits]

theorem strip_ink (l : ℕ) : (B.strip l).count true = B.ink l := by
  have he (xs : List ℕ) :
      (xs.flatMap (B.part l)).count true = (xs.map (fun g => Stroke.ink (B.body l g))).sum := by
    induction xs with
    | nil => rfl
    | cons g xs ih =>
      rw [flatMap_cons,count_append,ih,part,count_append,Stroke.ink_ok]
      simp [count_replicate]
  rw [strip,count_append,count_append,he]
  simp [ink,count_replicate,Piece.ink_eq,body]

def Fits : Prop := ∀ l g, (Stroke.text (B.body l g)).length = slots B.shape.k g*B.shape.n

variable {B} (hf : B.Fits)
include hf

theorem Fits.part_length (l g : ℕ) : (B.part l g).length = B.shape.width g := by
  rw [part,length_append,hf _ _,length_replicate,Shape.width]

theorem Fits.strip_length (l : ℕ) : (B.strip l).length = 4*B.shape.h := by
  have hl : ((range 8).flatMap (B.part l)).length = B.shape.panel := by
    simp [Shape.panel,length_flatMap,hf.part_length]
  rw [strip,length_append,length_append,hl,length_replicate,length_replicate,Shape.h]
  have he := B.shape.extra_ok
  change B.shape.extra+(B.shape.panel+B.last) = 8*B.shape.f at he
  omega

theorem Fits.price (l : ℕ) : Stroke.price (B.print l) = 4*B.shape.h+B.ink l := by
  rw [Stroke.price_eq,printed,hf.strip_length,strip_ink]

end Book

variable {α : Type} (T : Rules α)

def entries (l : ℕ) := (range (last T+1)).map (ask T l)

def answers (l g : ℕ) :=
  (entries T l).map (column (Nat.clog 2 (last T+1)) g)

def book : Book :=
  let k := Nat.clog 2 (last T+1)
  ⟨last T,memo 7 fun l =>
    let xs := entries T l
    memo 8 fun g => Piece.ofList (Stroke.pack (planes (xs.map (column k g)) (slots k g)))⟩

theorem answers_length (l g : ℕ) : (answers T l g).length = (book T).shape.n := by
  rw [answers,length_map,entries,length_map,length_range]; rfl

theorem body_eq (l g : ℕ) :
    Stroke.text ((book T).body l g) = planes (answers T l g) (slots (book T).shape.k g) := by
  simp only [book,Book.body,Book.piece,memo_eq,Piece.ofList,Stroke.text_pack]
  rfl

theorem fits : (book T).Fits := by
  intro l g
  rw [body_eq,planes_length,answers_length]

end UTMs.Binary14.Dense

module

public import UTMs.Binary14.Dense.ROM
public import UTMs.Binary14.Compact.Export

/-!
# Streaming the physical input

An initial panel needs one position of each signal plane. All remaining
positions are logical zeros, the repeated physical pair 01. Stream long
zero runs in blocks of 65536 physical bits.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact

def blank (n : ℕ) :=
  let u := Buffer.literal [false,true]
  Image.rep (n/32768) (.block (u.copiesOf 32768)) ++ .block (u.copiesOf (n%32768))

theorem blank_ok (n : ℕ) : (blank n).Forms (physical (replicate n false)) := by
  have he (m : ℕ) :
      copies m (copies 32768 (unit true)) = copies (m*32768) (unit true) := by
    induction m with
    | zero => rw [Nat.zero_mul]; rfl
    | succ m ih => rw [copies_succ,ih,← copies_add,Nat.succ_mul,Nat.add_comm]
  have h := (Image.Forms.rep (n/32768)
    (.block ((Buffer.literal_ok (unit true)).copiesOf 32768))).app
    (.block ((Buffer.literal_ok (unit true)).copiesOf (n%32768)))
  rw [he,← copies_add,show n/32768*32768+n%32768 = n by omega] at h
  rw [physical_zeros]
  exact h

def spreadImage (n : ℕ) (bs : Bits) :=
  let pad := blank (n-1)
  Image.join (fun b => Image.block (Buffer.literal (pair b)) ++ pad) bs

theorem spreadImage_ok (n : ℕ) (bs : Bits) :
    (spreadImage n bs).Forms (physical (spread n bs)) := by
  rw [spread,physical_flat]
  exact Image.join_ok _ _ (fun b =>
    (Image.Forms.block (Buffer.literal_ok (pair b))).app (blank_ok _)) _

namespace Shape

variable (S : Shape)

def groupImage (y : Mark) (g : ℕ) :=
  spreadImage S.n (y.code S.k g) ++ blank (S.guard g)

theorem groupImage_ok (y : Mark) (g : ℕ) :
    (S.groupImage y g).Forms (physical (S.initialGroup y g)) := by
  rw [initialGroup,physical_append]
  exact (spreadImage_ok _ _).app (blank_ok _)

def image (y : Mark) :=
  blank S.before ++ Image.join (S.groupImage y) (range 8) ++ blank (5*S.h)

end Shape

namespace Book

variable (B : Book)

theorem packet_ok (y : Mark) : (B.shape.image y).Forms (physical (B.packet y)) := by
  rw [packet,physical_append,physical_append,Shape.initial,physical_flat]
  exact ((blank_ok _).app (Image.join_ok _ _ (B.shape.groupImage_ok y) _)).app (blank_ok _)

def pack (xs : List Mark) := Image.join B.shape.image xs

def layout (g q : ℕ) (xs : Image) :=
  Image.block B.rom ++ (Image.bit false ++ (Image.gap (g+2) ++
    (Image.bit false ++ ((xs ++ blank (q*(39*B.shape.h))) ++ Image.bit false))))

end Book

variable {α : Type} (T : Rules α)

theorem pack_ok (xs : List α) : ((book T).pack (xs.map (mark T))).Forms
    (physical (xs.flatMap (frame T).packet)) := by
  have h := Image.join_ok (book T).shape.image (fun y => physical ((book T).packet y))
    (book T).packet_ok (xs.map (mark T))
  rw [flatMap_map] at h
  rw [physical_flat]
  exact h

variable [Nonempty α]

theorem layout_ok {xs : Image} {ys : List α}
    (h : xs.Forms (physical (ys.flatMap (frame T).packet))) (g q : ℕ) :
    ((book T).layout g q xs).Forms ((frame T).input g ⟨q,ys⟩) := by
  simp only [Frame.input,queue,Frame.payload,physical_append]
  exact (Image.Forms.block (rom_ok T)).app ((Image.bit_ok _).app ((Image.gap_ok _).app
    ((Image.bit_ok _).app ((h.app (blank_ok _)).app (Image.bit_ok _)))))

def image (g : ℕ) (c : Counter.Cfg α) :=
  let b := book T
  b.layout g c.pos (b.pack (c.data.map (mark T)))

theorem image_ok (g : ℕ) (c : Counter.Cfg α) :
    (image T g c).Forms ((frame T).input g c) :=
  layout_ok T (pack_ok T c.data) _ _

def fileWord (g : ℕ) (c : Counter.Cfg α) := Buffer.unpack (image T g c).output

theorem exported (g : ℕ) (c : Counter.Cfg α) :
    fileWord T g c = (frame T).input g c ++
      replicate (Buffer.padding ((frame T).input g c).length) false :=
  (image_ok T g c).output

end UTMs.Binary14.Dense

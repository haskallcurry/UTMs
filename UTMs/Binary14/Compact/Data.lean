module

public import UTMs.Binary14.Compact.ROM
public import UTMs.Binary14.Compact.Size

/-!
# A finite description of the entire input

Only the prefix-XOR memory is stored in full. Packet margins, rows and
the two unary stacks can all be repeated while streaming the data.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List

inductive Image
  | block (b : Buffer)
  | app (x y : Image)
  | rep (n : ℕ) (x : Image)

namespace Image

instance : Append Image := ⟨app⟩

inductive Forms : Image → Bits → Prop
  | block {b : Buffer} {w : Bits} (h : b.Holds w) : Forms (.block b) w
  | app {x y : Image} {u v : Bits} (hx : Forms x u) (hy : Forms y v) :
    Forms (x ++ y) (u ++ v)
  | rep {x : Image} {u : Bits} (n : ℕ) (hx : Forms x u) :
    Forms (.rep n x) (copies n u)

def bit (b : Bool) := block (Buffer.singleton b)

theorem bit_ok (b : Bool) : (bit b).Forms [b] := .block (Buffer.singleton_ok b)

def gap (n : ℕ) :=
  rep (n/65536) (block (Buffer.ones 65536)) ++ block (Buffer.ones (n%65536))

theorem gap_ok (n : ℕ) : (gap n).Forms (replicate n true) := by
  have hh (i : ℕ) : copies i (replicate 65536 true) = replicate (i*65536) true := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [copies_succ, ih, ← replicate_add, Nat.succ_mul, Nat.add_comm]
  have hx := (Forms.rep (n/65536) (.block (Buffer.ones_ok 65536))).app
    (.block (Buffer.ones_ok (n%65536)))
  rw [hh, ← replicate_add, show n/65536*65536+n%65536 = n by omega] at hx
  exact hx

def join {α : Type} (f : α → Image) : List α → Image
  | [] => block Buffer.nil
  | x :: xs => f x ++ join f xs

theorem join_ok {α : Type} (f : α → Image) (g : α → Bits) (h : ∀ i, (f i).Forms (g i))
    (xs : List α) : (join f xs).Forms (xs.flatMap g) := by
  induction xs with
  | nil => exact .block Buffer.nil_ok
  | cons x _ ih => exact (h x).app ih

end Image

theorem physical_copies (w : Bits) (n : ℕ) :
    physical (copies n w) = copies n (physical w) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ, physical_append, ih, copies_succ n (physical w)]

theorem physical_flat {α : Type} (f : α → Bits) (xs : List α) :
    physical (xs.flatMap f) = xs.flatMap (fun x => physical (f x)) := by
  simp only [physical, flatMap_assoc]

namespace Rules

variable {α : Type} (T : Rules α)

def margin (n : ℕ) :=
  Image.rep n (.block ((Buffer.literal [false,true]).copiesOf T.h))

theorem margin_ok (n : ℕ) :
    (T.margin n).Forms (physical (replicate (n*T.h) false)) := by
  rw [physical_zeros]
  have he : copies n (copies T.h (unit true)) = copies (n*T.h) (unit true) := by
    induction n with
    | zero => rw [Nat.zero_mul]; rfl
    | succ n ih => rw [copies_succ, ih, ← copies_add, Nat.succ_mul, Nat.add_comm]
  rw [← he]
  exact .rep _ (.block ((Buffer.literal_ok [false,true]).copiesOf _))

def packetImage (x : α) := T.margin 149 ++
  Image.block ((Buffer.literal (physical (T.initialRow x))).copiesOf T.r) ++ T.margin 5

theorem packetImage_ok (x : α) : (T.packetImage x).Forms (physical (T.packet x)) := by
  have he : T.initialPanel x = copies T.r (T.initialRow x) := by
    rw [initialPanel, rows, flatMap_def, map_const', length_range']
    rfl
  rw [packet, physical_append, physical_append, he, physical_copies]
  exact ((T.margin_ok 149).app (.block ((Buffer.literal_ok _).copiesOf _))).app (T.margin_ok 5)

def packets (xs : List α) := Image.join T.packetImage xs

theorem packets_ok (xs : List α) : (T.packets xs).Forms (physical (xs.flatMap T.packet)) := by
  rw [physical_flat]
  exact Image.join_ok _ _ T.packetImage_ok _

def layoutImage (g q : ℕ) (xs : Image) :=
  Image.block T.rom ++ (Image.bit false ++ (Image.gap (g+2) ++
    (Image.bit false ++ ((xs ++ T.margin (q*39)) ++ Image.bit false))))

theorem layoutImage_ok [Nonempty α] {xs : Image} {ys : List α}
    (h : xs.Forms (physical (ys.flatMap T.packet))) (g q : ℕ) :
    (T.layoutImage g q xs).Forms (T.input g ⟨q,ys⟩) := by
  simp only [input, queue, payload, physical_append, unitSize, ← Nat.mul_assoc q]
  exact (Image.Forms.block T.rom_ok).app ((Image.bit_ok _).app ((Image.gap_ok _).app
    ((Image.bit_ok _).app ((h.app (T.margin_ok _)).app (Image.bit_ok _)))))

end Rules

end UTMs.Binary14.Compact

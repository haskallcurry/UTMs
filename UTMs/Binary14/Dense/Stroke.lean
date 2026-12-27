module

public import UTMs.Binary14.Compact.Schedule

/-!
# Printing a string from its runs

A logical zero can print any run of ones followed by any run of zeros.
One such pair of runs fits in a single input cell. Grouping these pairs
lets the printer use space proportional to the number of alternations.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact

structure Stroke where
  high : ℕ
  low : ℕ
  deriving Inhabited, Repr

namespace Stroke

def cmd (s : Stroke) := cmds (2*s.high) ++ cmds s.low

def reply (s : Stroke) (b : Bool) :=
  pulse s.high b ++ replicate s.low false

def bits (s : Stroke) := replicate s.high true ++ replicate s.low false

def cost (s : Stroke) := 2*s.high+s.low

theorem ok (s : Stroke) (b : Bool) : Build s.cmd [b] (s.reply b) s.cost :=
  print_pair _ _ _

def text (ps : List Stroke) := ps.flatMap bits

def price (ps : List Stroke) := (ps.map cost).sum

@[simp] theorem text_append (p q : List Stroke) : text (p ++ q) = text p ++ text q :=
  flatMap_append

@[simp] theorem price_append (p q : List Stroke) : price (p ++ q) = price p + price q := by
  rw [price,map_append,sum_append]; rfl

theorem price_eq (ps : List Stroke) : price ps = (text ps).length + (text ps).count true := by
  induction ps with
  | nil => rfl
  | cons s ps ih =>
    rw [price,map_cons,sum_cons,← price,ih]
    simp only [text, flatMap_cons,length_append,count_append]
    simp [bits,cost,count_replicate]
    omega

theorem print (ps : List Stroke) :
    Build (ps.flatMap cmd) (replicate ps.length false) (text ps) (price ps) := by
  induction ps with
  | nil => exact .nil
  | cons s ps ih =>
    rw [length_cons,replicate_succ,price,map_cons,sum_cons]
    exact (s.ok false).append ih

/-- Prepending a zero just before a run of ones begins a new stroke. -/
def push (b : Bool) : List Stroke → List Stroke
  | [] => [⟨b.toNat,(!b).toNat⟩]
  | ⟨i,j⟩ :: ps =>
    if b then ⟨i+1,j⟩ :: ps
    else if i = 0 then ⟨0,j+1⟩ :: ps
    else ⟨0,1⟩ :: ⟨i,j⟩ :: ps

def pack (w : Bits) := w.foldr push [⟨0,0⟩]

theorem text_push (b : Bool) (ps : List Stroke) : text (push b ps) = b :: text ps := by
  cases ps with
  | nil => cases b <;> rfl
  | cons s ps =>
    rcases s with ⟨_|i,j⟩ <;> cases b <;>
      simp [push,text,bits,replicate_succ]

@[simp] theorem text_pack (w : Bits) : text (pack w) = w := by
  induction w with
  | nil => rfl
  | cons b w ih => rw [pack,foldr_cons,text_push,← pack,ih]

/-- Every input bit adds at most one stroke. -/
theorem pack_bound (w : Bits) : (pack w).length ≤ w.length+1 := by
  induction w with
  | nil => exact le_rfl
  | cons b w ih =>
    rw [pack,foldr_cons,← pack,length_cons]
    cases he : pack w with
    | nil => simp [push]
    | cons s ps =>
      rw [he,length_cons] at ih
      rcases s with ⟨i,j⟩
      rw [push]
      split_ifs <;> simp only [length_cons] <;> omega

end Stroke

end UTMs.Binary14.Dense

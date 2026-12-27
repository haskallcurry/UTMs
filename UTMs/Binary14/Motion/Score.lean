module

public import UTMs.Binary14.Motion.Phrase
public import UTMs.Binary14.Motion.Tiles

/-!
# Cost of a shared word

The physical bits a packet prints depend only on its label. Each pass
computes its length and its combined output statistics in one traversal
of the dictionaries, preserving the order of the printed bits.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

variable {α β : Type}

structure Score where
  length : ℕ
  written : Stats
  deriving Repr

namespace Score

open List

def nil : Score := ⟨0,Stats.nil⟩
def one (a : Stats) : Score := ⟨1,a⟩

def append (a b : Score) : Score := ⟨a.length+b.length,a.written ++ b.written⟩

def sum (f : α → Score) : List α → Score
  | [] => nil
  | x :: xs => append (f x) (sum f xs)

theorem sum_append (f : α → Score) (xs ys : List α) :
    sum f (xs ++ ys) = append (sum f xs) (sum f ys) := by
  induction xs with
  | nil => simp [sum,nil,append]
  | cons x xs ih => simp only [cons_append,sum,ih,append,Nat.add_assoc,Stats.assoc]

theorem sum_flatMap (f : α → Score) (g : β → List α) (xs : List β) :
    sum f (xs.flatMap g) = sum (fun i => sum f (g i)) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [flatMap_cons,sum_append,ih,sum]

theorem sum_one (f : α → Stats) (xs : List α) :
    sum (fun x => one (f x)) xs = ⟨xs.length,Stats.join f xs⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sum,ih,Stats.join,length_cons,Nat.add_comm]
    rfl

end Score

namespace Phrase

open List

def tally : {α : Type} → Phrase α → (α → Score) → Score
  | _, direct xs, f => Score.sum f xs
  | _, sub d p, f =>
    let t := d.map (Score.sum f)
    tally p (fun i => t[i]?.getD Score.nil)

theorem tally_ok (p : Phrase α) (f : α → Score) : p.tally f = Score.sum f p.expand := by
  induction p with
  | direct _ => rfl
  | sub d p ih =>
    rw [tally,expand,ih,Score.sum_flatMap]
    apply congrArg (fun g => Score.sum g p.expand)
    funext i
    rw [getElem?_map,look]
    cases d[i]? <;> rfl

def score (p : Phrase α) (f : α → Stats) := p.tally (fun x => Score.one (f x))

theorem score_ok (p : Phrase α) (f : α → Stats) :
    p.score f = ⟨p.expand.length, Stats.join f p.expand⟩ := by
  rw [score,tally_ok,Score.sum_one]

end Phrase

end UTMs.Binary14.Motion

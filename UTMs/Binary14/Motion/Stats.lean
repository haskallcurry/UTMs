module

public import UTMs.Binary14.Motion.Queue

/-!
# Three statistics of the bits written by a chunk

Every append produces exactly one 1 and either zero or one 0. Keep
the two counts and twice the number of ordered pairs of positions
with a 0 before a 1. This last number accounts for the two extra moves
on later sweeps for every previously inserted zero.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open List

abbrev Bits := List Bool

structure Stats where
  zeros : ℕ
  ones : ℕ
  twice : ℕ
  deriving Repr, DecidableEq

namespace Stats

def nil : Stats := ⟨0,0,0⟩
def size (a : Stats) := a.zeros+a.ones
def app (a b : Stats) :=
  mk (a.zeros+b.zeros) (a.ones+b.ones) (a.twice+b.twice+2*a.zeros*b.ones)

instance : Append Stats := ⟨app⟩

@[simp] theorem nil_app (a : Stats) : nil ++ a = a := by
  change app nil a = _
  simp [app,nil]

@[simp] theorem app_nil (a : Stats) : a ++ nil = a := by
  change app a nil = _
  simp [app,nil]

theorem assoc (a b c : Stats) : a ++ b ++ c = a ++ (b ++ c) := by
  change app (app a b) c = app a (app b c)
  simp only [app, Nat.add_mul, Nat.mul_add, Stats.mk.injEq]
  omega

@[simp] theorem app_zeros (a b : Stats) : (a ++ b).zeros = a.zeros+b.zeros := rfl
@[simp] theorem app_ones (a b : Stats) : (a ++ b).ones = a.ones+b.ones := rfl
theorem app_twice (a b : Stats) :
    (a ++ b).twice = a.twice + b.twice + 2*a.zeros*b.ones := rfl

@[simp] theorem app_size (a b : Stats) : (a ++ b).size = a.size + b.size := by
  simp only [size, app_zeros, app_ones]
  omega

def bit (b : Bool) : Stats := ⟨(!b).toNat,b.toNat,0⟩

def ofBits : Bits → Stats
  | [] => nil
  | b :: w => bit b ++ ofBits w

theorem ofBits_append (u v : Bits) : ofBits (u ++ v) = ofBits u ++ ofBits v := by
  induction u with
  | nil => rw [nil_append, ofBits, nil_app]
  | cons b u ih => rw [cons_append, ofBits, ofBits, ih, assoc]

theorem ofBits_size (w : Bits) : (ofBits w).size = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [ofBits, app_size, ih, length_cons, Nat.add_comm]
    cases b <;> rfl

theorem ofBits_zeros (w : Bits) : (ofBits w).zeros = w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [ofBits, app_zeros, ih, count_cons, Nat.add_comm]
    cases b <;> rfl

theorem ofBits_ones (w : Bits) : (ofBits w).ones = w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [ofBits, app_ones, ih, count_cons, Nat.add_comm]
    cases b <;> rfl

def repeated (n : ℕ) (a : Stats) :=
  mk (n*a.zeros) (n*a.ones) (n*a.twice + n*(n-1)*a.zeros*a.ones)

theorem repeated_succ (n : ℕ) (a : Stats) : repeated (n+1) a = a ++ repeated n a := by
  change _ = app _ _
  simp only [repeated, app, Stats.mk.injEq, Nat.add_sub_cancel]
  cases n <;> grind

theorem ofBits_copies (w : Bits) (n : ℕ) :
    ofBits (copies n w) = repeated n (ofBits w) := by
  induction n with
  | zero => simp [ofBits,repeated,nil]
  | succ n ih => rw [copies_succ, ofBits_append, ih, repeated_succ]

def join {α : Type} (f : α → Stats) : List α → Stats
  | [] => nil
  | x :: xs => f x ++ join f xs

theorem join_ok {α : Type} (f : α → Stats) (g : α → Bits) (h : ∀ i, f i = ofBits (g i))
    (xs : List α) : join f xs = ofBits (xs.flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x _ ih => rw [flatMap_cons, ofBits_append, join, h, ih]

end Stats

end UTMs.Binary14.Motion

module

public import UTMs.Binary14.Compact.Build

/-!
# Packed bit strings

The first cell is the low bit. All the remaining bits above the stated
length are zero. Concatenation and repetition use arbitrary precision
integer operations, so no cons cell per bit is needed.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List

structure Buffer where
  size : ℕ
  bits : ℕ
  deriving Repr, DecidableEq

namespace Buffer

def app (x y : Buffer) := mk (x.size+y.size) (x.bits ||| (y.bits <<< x.size))
instance : Append Buffer := ⟨app⟩

def nil := mk 0 0
def zeros (n : ℕ) := mk n 0
def ones (n : ℕ) := mk n ((1 <<< n)-1)
def singleton (b : Bool) := mk 1 b.toNat

def literal : Bits → Buffer
  | [] => nil
  | b :: w => singleton b ++ literal w

/-- Concatenate n copies by doubling. -/
def copiesOf (x : Buffer) (n : ℕ) : Buffer :=
  if n = 0 then nil
  else
    let h := copiesOf x (n/2)
    if n%2 = 0 then h ++ h else x ++ (h ++ h)
termination_by n
decreasing_by omega

def join {α : Type} (f : α → Buffer) : List α → Buffer
  | [] => nil
  | x :: xs => f x ++ join f xs

/-- A balanced tree of concatenations for long, nonuniform sequences. -/
def collect (f : ℕ → Buffer) (i n : ℕ) : Buffer :=
  if n = 0 then nil else if n = 1 then f i
  else collect f i (n/2) ++ collect f (i+n/2) (n-n/2)
termination_by n
decreasing_by all_goals omega

structure Holds (x : Buffer) (w : Bits) : Prop where
  size : x.size = w.length
  atBit : ∀ i, x.bits.testBit i = w[i]?.getD false

variable {x y : Buffer} {w v : Bits}

theorem Holds.app (hx : x.Holds w) (hy : y.Holds v) : (x ++ y).Holds (w ++ v) := by
  constructor
  · exact (congrArg₂ Nat.add hx.size hy.size).trans length_append.symm
  · intro i
    change (x.bits ||| (y.bits <<< x.size)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, hx.size, hx.atBit, hy.atBit]
    by_cases h : i < w.length
    · simp [getElem?_append_left h, show ¬i ≥ w.length by omega]
    · have h' : w.length ≤ i := by omega
      simp only [getElem?_append_right h', getElem?_eq_none h', Option.getD_none, h',
        decide_true, Bool.true_and, Bool.false_or]

theorem nil_ok : nil.Holds [] := ⟨rfl, fun i => by simp [nil]⟩

theorem zeros_ok (n : ℕ) : (zeros n).Holds (replicate n false) := by
  refine ⟨length_replicate.symm, fun i => ?_⟩
  simp only [zeros, getElem?_replicate, Nat.zero_testBit]
  split <;> rfl

theorem ones_ok (n : ℕ) : (ones n).Holds (replicate n true) := by
  refine ⟨length_replicate.symm, fun i => ?_⟩
  simp only [ones, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, getElem?_replicate]
  split <;> simp_all

theorem singleton_ok (b : Bool) : (singleton b).Holds [b] := by
  cases b
  · exact zeros_ok 1
  · exact ones_ok 1

theorem literal_ok (w : Bits) : (literal w).Holds w := by
  induction w with
  | nil => exact nil_ok
  | cons b w ih => exact (singleton_ok b).app ih

theorem Holds.copiesOf (hx : x.Holds w) (n : ℕ) : (x.copiesOf n).Holds (copies n w) := by
  rw [Buffer.copiesOf]
  split
  · subst n; exact nil_ok
  · have hh := hx.copiesOf (n/2)
    have h := hh.app hh
    rw [← copies_add] at h
    split
    · rwa [show n/2+n/2 = n by omega] at h
    · have h' := hx.app h
      rw [← copies_succ, show n/2+n/2+1 = n by omega] at h'
      exact h'
termination_by n
decreasing_by omega

theorem join_ok {α : Type} (f : α → Buffer) (g : α → Bits) (xs : List α)
    (h : ∀ i, (f i).Holds (g i)) : (join f xs).Holds (xs.flatMap g) := by
  induction xs with
  | nil => exact nil_ok
  | cons x xs ih => exact (h x).app ih

theorem collect_ok (f : ℕ → Buffer) (g : ℕ → Bits) (h : ∀ i, (f i).Holds (g i)) (i n : ℕ) :
    (collect f i n).Holds ((range' i n).flatMap g) := by
  rw [collect]
  split
  · subst n; exact nil_ok
  split
  · subst n; simpa using h i
  · have hh := (collect_ok f g h i (n/2)).app (collect_ok f g h (i+n/2) (n-n/2))
    rw [← flatMap_append, show i+n/2 = i+1*(n/2) by omega, range'_append,
      Nat.add_sub_of_le (by omega), Nat.one_mul] at hh
    exact hh
termination_by n
decreasing_by all_goals omega

end Buffer

end UTMs.Binary14.Compact

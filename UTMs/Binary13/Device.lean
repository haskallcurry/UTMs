module

public import UTMs.Binary13.Train
public import UTMs.Binary13.Drain
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option

/-!
# An interface for programmable rows

Ordinary packets can open or close a small displacement. Their decoded
value depends on that displacement and on a second, half-period bit.
A growing train toggles the latter bit. A row of drain packets halts.
-/

@[expose] public section

namespace UTMs.Binary13

open List

inductive Face (A : Type)
  | blank | pad | letter (x : A)
  deriving DecidableEq, Fintype

inductive Cell (A E : Type)
  | normal (x : Face A) (before after : Option E)
  | grow | drain
  deriving DecidableEq, Fintype

variable {A E : Type}

def plain (x : Face A) : Cell A E := .normal x none none

abbrev Rule (A E : Type) := Face A → Bool → Option E → Cell A E

structure Device (f : Rule A E) where
  period : Period
  r : ℕ
  U : ℕ
  fine : Option E → ℕ
  neutral : fine none = 0
  word : Cell A E → List Bool
  valid : ∀ x, Binary14.Valid (word x)
  even : ∀ x, zeros (word x) = false
  shift : ∀ x b e e',
    period.Flow ((if b then r*U else 0) + fine e) (word (.normal x e e'))
      ((if b then r*U else 0) + fine e') (word (f x b e))
  steady : ∀ x b e,
    period.Flow ((if b then r*U else 0) + fine e) (word (plain x))
      ((if b then r*U else 0) + fine e) (word (f x b e))
  grow : Train period r U (word .grow) (word (plain .blank)) (word (plain .pad))
  stop : ∀ n, period.Ends 0 (copies n (word .drain))

namespace Device

variable {f : Rule A E} (D : Device f)

def write (xs : List (Cell A E)) := xs.flatMap D.word

def offset (b : Bool) (e : Option E) := (if b then D.r*D.U else 0) + D.fine e

@[simp] theorem zero : D.offset false none = 0 := by simp [offset,D.neutral]
@[simp] theorem half : D.offset true none = D.r*D.U := by simp [offset,D.neutral]
@[simp] theorem write_nil : D.write [] = [] := rfl
@[simp] theorem write_cons (x : Cell A E) (xs) :
    D.write (x::xs) = D.word x ++ D.write xs := rfl
@[simp] theorem write_append (xs ys) : D.write (xs ++ ys) = D.write xs ++ D.write ys :=
  flatMap_append
@[simp] theorem write_replicate (n : ℕ) (x : Cell A E) :
    D.write (replicate n x) = copies n (D.word x) := flatMap_replicate

theorem good (xs : List (Cell A E)) : Good (token true ++ D.write xs) := by
  induction xs with
  | nil => exact ⟨valid_token true,rfl⟩
  | cons x xs ih =>
    have hv : Binary14.Valid (D.write xs) := ih.1.tail.tail.tail
    exact ⟨(valid_token _).append ((D.valid _).append hv),
      by rw [write_cons,zeros_append,zeros_append,D.even,Bool.false_xor,← zeros_append]; exact ih.2⟩

end Device

end UTMs.Binary13

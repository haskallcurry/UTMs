module

public import UTMs.Binary14.Dense.Band

/-!
# Address and shift signals

There are seven output strips. In a strip used by a given parent, the
column at its reversed address stores the requested child. All signals
in an unused column can be zero.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact
open Counter (Shift)

/-- Cache the first n values in an array without changing the function. -/
structure Memo (β : Type) where
  values : Array β
  fallback : ℕ → β

def Memo.get {β : Type} (m : Memo β) (i : ℕ) :=
  match m.values[i]? with
  | none => m.fallback i
  | some v => v

def memo {β : Type} (n : ℕ) (f : ℕ → β) : Memo β :=
  ⟨Array.ofFn (fun j : Fin n => f j.val),f⟩

theorem memo_eq {β : Type} (n : ℕ) (f : ℕ → β) : (memo n f).get = f := by
  funext i
  by_cases h : i < n <;> simp [Memo.get,memo,h]

structure Mark where
  number : ℕ
  shift : Shift

def slots (k g : ℕ) : ℕ :=
  match g with
  | 0 => k+2
  | 3 => 2
  | 7 => k+1
  | _ => 1

def Mark.code (y : Mark) (k g : ℕ) : Bits :=
  let c := ctl y.shift
  match g with
  | 0 => address k y.number false ++ [c 0]
  | 1 => [c 1]
  | 2 => [c 2]
  | 3 => [c 3,c 4]
  | 4 => [c 5]
  | 5 => [c 6]
  | 7 => address k y.number true
  | _ => [c 7]

@[simp] theorem Mark.length (y : Mark) (k g : ℕ) :
    (y.code k g).length = slots k g := by
  match g with
  | 0 | 7 => simp [code,slots]
  | 1 | 2 | 3 | 4 | 5 | 6 | _+8 => rfl

variable {α : Type} (T : Rules α)

def mark (x : α) : Mark := ⟨T.number x,T.move x⟩

def last := T.size-1

theorem bound (x : α) : T.number x ≤ last T := by have := T.bound x; unfold last; omega

def ask (l i : ℕ) : Option Mark := do
  let x ← T.label (last T-i)
  let a := T.move x
  let j := recoverGrid a l
  if select a j = l then
    some (mark T (T.write x ((7-j)%4) (j/4)))
  else none

theorem ask_eq (x : α) {q t : ℕ} (hq : q < 4) (ht : t < (T.out x q).length) :
    ask T (select (T.move x) (grid q t)) (last T-T.number x) =
      some (mark T (T.out x q)[t]) := by
  have hx := bound T x
  have hh : t < count q (T.move x) := by simpa only [Rules.length_out] using ht
  have := (T.move x).bound
  have h₁ : (7-grid q t)%4 = q := by unfold grid Compact.count at *; omega
  have h₂ : grid q t/4 = t := by unfold grid Compact.count at *; omega
  rw [ask,show last T-(last T-T.number x) = T.number x by omega,T.recover,T.get_out]
  simp only [bind,Option.bind,recover_select _ (grid_bounds hh),h₁,h₂,↓reduceIte]

def column (k g : ℕ) : Option Mark → Bits
  | some y => y.code k g
  | none => replicate (slots k g) false

@[simp] theorem column_length (k g : ℕ) (y : Option Mark) :
    (column k g y).length = slots k g := by cases y <;> simp [column]

end UTMs.Binary14.Dense

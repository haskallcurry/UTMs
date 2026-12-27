module

public import UTMs.Binary14.Compact.Address

/-!
# Relating the four-position table to seven lookup regions

The number j of the required output region is 3 + 4t - q for counter
q and child t. It determines both inputs to the write rule other than
the letter. The address shift selects a different row for each letter.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List
open Counter (Shift)

def grid (q t : ℕ) := 3 + 4*t - q

theorem grid_bounds {a : Shift} {q t : ℕ} (ht : t < count q a) :
    grid q t < 3+a.code := by unfold grid count at *; omega

def select (a : Shift) (j : ℕ) : ℕ :=
  (match a with
    | .down => [1,4,6]
    | .same => [0,2,4,6]
    | .up => [0,2,3,5,6])[j]?.getD 0

def recoverGrid (a : Shift) (l : ℕ) : ℕ :=
  (match a with
    | .down => [0,0,0,0,1,0,2]
    | .same => [0,0,1,0,2,0,3]
    | .up => [0,0,1,2,0,3,4])[l]?.getD 0

theorem recover_select (a : Shift) {j : ℕ} (hj : j < 3+a.code) :
    recoverGrid a (select a j) = j := by
  have hb := a.bound
  have hh : ∀ i : Fin 5, i.val < 3+a.code → recoverGrid a (select a i) = i.val := by
    cases a <;> decide
  exact hh ⟨j, by omega⟩ hj

/-- The first four pulses are long for stationary and increasing labels.
The last four are long only for increasing labels. -/
def ctl (a : Shift) (i : ℕ) := decide (i < 4*a.code)

def slots (k g : ℕ) : ℕ :=
  match g with
  | 0 | 7 => k + 2
  | 3 => 2
  | _ => 1

def offset (k g : ℕ) : ℕ := ((range g).map (slots k)).sum

theorem offset_eight (k : ℕ) : offset k 8 = 2*k + 11 := by
  change k+2+(1+(1+(2+(1+(1+(1+((k+2)+0))))))) = _
  omega

theorem offset_mono (k : ℕ) {g n : ℕ} (hg : g < n) :
    offset k g + slots k g ≤ offset k n := by
  rw [show n = (g+1)+(n-(g+1)) by omega, offset, offset, range_add, range_succ, map_append,
    map_append, sum_append, sum_append, map_singleton, sum_singleton]
  omega

/-- Put one list of signals in each of the eight groups, then pad. -/
def columns (s k : ℕ) (f : ℕ → Bits) :=
  (range 8).flatMap f ++ replicate (s-(2*k+11)) false

theorem column_length {k : ℕ} {f : ℕ → Bits} (hf : ∀ j, (f j).length = slots k j)
    (n : ℕ) : ((range n).flatMap f).length = offset k n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [range_succ, flatMap_append, length_append, ih, flatMap_singleton, hf,
      offset, offset, range_succ, map_append, sum_append, map_singleton, sum_singleton]

theorem columns_length {s k : ℕ} {f : ℕ → Bits} (hs : 2*k+11 ≤ s)
    (hf : ∀ j, (f j).length = slots k j) : (columns s k f).length = s := by
  rw [columns, length_append, column_length hf, offset_eight, length_replicate]
  omega

theorem columns_at (s : ℕ) {k g : ℕ} {f : ℕ → Bits}
    (hf : ∀ j, (f j).length = slots k j) (hg : g < 8) :
    At (coded (columns s k f)) (2*offset k g) (coded (f g)) := by
  rw [columns, coded_append]
  apply At.right
  rw [show 8 = (g+1)+(8-(g+1)) by omega, range_add, range_succ,
    flatMap_append, flatMap_append, flatMap_singleton, coded_append, coded_append,
    ← column_length hf g, ← coded_length]
  exact At.middle _ _ _

namespace Rules

variable {α : Type} (T : Rules α)

def code (x : α) (g : ℕ) : Bits :=
  let c := ctl (T.move x)
  match g with
  | 0 => address T.k (T.number x) false ++ [c 0]
  | 1 => [c 1]
  | 2 => [c 2]
  | 3 => [c 3, c 4]
  | 4 => [c 5]
  | 5 => [c 6]
  | 7 => false :: address T.k (T.number x) true
  | _ => [c 7]

theorem code_length (x : α) (g : ℕ) : (T.code x g).length = slots T.k g := by
  match g with
  | 0 | 7 => simp [code, slots]
  | 1 | 2 | 3 | 4 | 5 | 6 | _+8 => rfl

/-- For column group g on row i, reconstruct the parent address. -/
def ask (l i g : ℕ) : Bits :=
  match T.label (T.r + T.u*g - i) with
  | none => replicate (slots T.k g) false
  | some x =>
    let j := recoverGrid (T.move x) l
    T.code (T.write x ((7-j)%4) (j/4)) g

theorem ask_length (l i g : ℕ) : (T.ask l i g).length = slots T.k g := by
  rw [ask]; split
  · exact length_replicate
  · exact T.code_length _ _

theorem ask_eq (x : α) {q t : ℕ} (hq : q < 4) (ht : t < (T.out x q).length) (g : ℕ) :
    T.ask (select (T.move x) (grid q t)) (T.r - T.number x + T.u*g) g =
      T.code (T.out x q)[t] g := by
  have hx := T.label_lt x
  have hb := grid_bounds (a := T.move x) (T.length_out x q ▸ ht)
  have := (T.move x).bound
  have ht' : t < count q (T.move x) := by simpa only [length_out] using ht
  have h₁ : (7-grid q t)%4 = q := by unfold grid count at *; omega
  have h₂ : grid q t/4 = t := by unfold grid count at *; omega
  rw [ask, show T.r + T.u*g - (T.r - T.number x + T.u*g) = T.number x by omega,
    T.recover, T.get_out]
  simp only [recover_select _ hb, h₁, h₂]

end Rules

end UTMs.Binary14.Compact

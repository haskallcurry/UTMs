module

public import UTMs.Binary14.Tiles

/-!
# Finite words represented by a length and a cell function

Only in-bounds indices matter. Concatenation and fixed-length
substitution compute a requested cell without expanding the words.
-/

@[expose] public section

namespace UTMs.Binary14.Access

open List Counter

structure View (α : Type) where
  size : ℕ
  get : ℕ → α

namespace View

variable {α β : Type}

structure Represents (v : View α) (xs : List α) : Prop where
  length : xs.length = v.size
  get : ∀ i < v.size, xs[i]? = some (v.get i)

def cat (v w : View α) : View α :=
  ⟨v.size+w.size, fun i => if i < v.size then v.get i else w.get (i-v.size)⟩

instance : Append (View α) := ⟨cat⟩

def fill (n : ℕ) (x : α) : View α := ⟨n, fun _ => x⟩
def one (x : α) := fill 1 x

def literal [Inhabited α] (xs : List α) : View α :=
  ⟨xs.length, fun i => xs[i]?.getD default⟩

def map (f : α → β) (v : View α) : View β := ⟨v.size, f ∘ v.get⟩

def expand (v : View α) (n : ℕ) (f : α → View β) : View β :=
  ⟨n*v.size, fun i => (f (v.get (i/n))).get (i%n)⟩

theorem length_cat (v w : View α) : (v++w).size = v.size+w.size := rfl
theorem get_cat (v w : View α) (i : ℕ) :
    (v++w).get i = if i < v.size then v.get i else w.get (i-v.size) := rfl

theorem filled (n : ℕ) (x : α) : (fill n x).Represents (replicate n x) := by
  refine ⟨length_replicate, ?_⟩
  intro i hi
  simp [(show i < n from hi), fill]

theorem single (x : α) : (one x).Represents [x] := filled 1 x

theorem exact_literal [Inhabited α] (xs : List α) : (literal xs).Represents xs := by
  refine ⟨rfl, ?_⟩
  intro i hi
  simp [literal, getElem?_eq_getElem (show i < xs.length from hi)]

theorem nums (n : ℕ) : (⟨n,id⟩ : View ℕ).Represents (range n) := by
  refine ⟨length_range, ?_⟩
  intro i hi
  simp [(show i < n from hi)]

variable {v w : View α} {xs ys : List α}

theorem Represents.append (hv : v.Represents xs) (hw : w.Represents ys) :
    (v++w).Represents (xs++ys) := by
  refine ⟨by rw [length_append, length_cat, hv.length, hw.length], ?_⟩
  intro i hi
  rw [length_cat] at hi
  rw [get_cat]
  split
  · rename_i h
    rw [getElem?_append_left (by rw [hv.length]; exact h), hv.get i h]
  · rename_i h
    rw [getElem?_append_right (by rw [hv.length]; omega), hv.length, hw.get _ (by omega)]

theorem Represents.map (hv : v.Represents xs) (f : α → β) :
    (v.map f).Represents (xs.map f) := by
  refine ⟨by rw [length_map, hv.length]; rfl, ?_⟩
  intro i hi
  rw [getElem?_map, hv.get i hi]
  rfl

theorem Represents.expand (hv : v.Represents xs) {n : ℕ}
    {f : α → View β} {g : α → List β}
    (h : ∀ x, (f x).Represents (g x)) (hs : ∀ x, (f x).size = n) :
    (v.expand n f).Represents (xs.flatMap g) := by
  have he (x) : (g x).length = n := (h x).length.trans (hs x)
  refine ⟨by rw [uniform_length he, hv.length]; rfl, ?_⟩
  intro i hi
  change i < n * v.size at hi
  have hn : n > 0 := Nat.pos_of_mul_pos_right (by omega : 0 < n*v.size)
  have ht := Nat.mod_lt i hn
  have hk : i/n < v.size := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [Nat.mul_comm])
  have hu : i/n < xs.length := by rwa [hv.length]
  have hw : xs = xs.take (i/n) ++ v.get (i/n) :: xs.drop (i/n+1) := by
    have hc := hv.get _ hk
    rw [getElem?_eq_getElem hu, Option.some.injEq] at hc
    rw [← hc, ← drop_eq_getElem_cons hu, take_append_drop]
  rw [hw, flatMap_append, flatMap_cons]
  refine (get_inside (i := i%n) (by rwa [he]) ?_).trans ((h _).get _ (by rwa [hs]))
  rw [uniform_length he, length_take, Nat.min_eq_left hu.le, Nat.div_add_mod]

def cell (v : View Bool) (i : ℕ) := if i < v.size then v.get i else false

theorem Represents.cell {u : View Bool} {ws : List Bool} (h : u.Represents ws) (i : ℕ) :
    u.cell i = ws[i]?.getD false := by
  rw [View.cell]
  split
  · rename_i hi
    rw [h.get i hi]; rfl
  · rw [getElem?_eq_none (by rw [h.length]; omega)]; rfl

end View

end UTMs.Binary14.Access

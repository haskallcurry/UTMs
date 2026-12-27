module

public import UTMs.Binary14.Lookup

/-!
# Printing a requested bit in a constant-size tile

A tile occupies 16 output bits and has either 12 or 13 atoms. The first
bit is freely chosen in both cases. This separates the layout of the
lookup table from the cost of the cyclic program.
-/

@[expose] public section

namespace UTMs.Binary14.Counter

open List Words

theorem split_flat {β : Type} (f : ℕ → List β) {k n : ℕ} (hk : k < n) :
    ∃ ys, (range n).flatMap f = (range k).flatMap f ++ (f k ++ ys) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [hm, range_add, range_succ, flatMap_append, flatMap_append, flatMap_singleton,
    append_assoc]
  exact ⟨_, rfl⟩

theorem get_inside {β : Type} {xs ys zs : List β} {i j : ℕ} (hi : i < ys.length)
    (hj : j = xs.length + i) : (xs ++ (ys ++ zs))[j]? = ys[i]? := by
  rw [getElem?_append_right (by omega), show j - xs.length = i by omega,
    getElem?_append_left hi]

theorem uniform_length {α β : Type} {f : α → List β} {m : ℕ}
    (h : ∀ i, (f i).length = m) (xs : List α) :
    (xs.flatMap f).length = m * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [flatMap_cons, length_append, h, ih, length_cons, Nat.mul_succ, Nat.add_comm]

def tile (j : ℕ) (b : Bool) : Word :=
  let zeros := if exceptional j then replicate 8 false else replicate 10 false
  let ones := if exceptional j then replicate 4 true else replicate 3 true
  if b then ones ++ zeros else zeros ++ ones

theorem tile_length (j : ℕ) (b : Bool) : (tile j b).length = weight j := by
  unfold tile weight
  cases exceptional j <;> cases b <;> rfl

theorem tile_size (j : ℕ) (b : Bool) : (emit true (tile j b)).length = 16 := by
  unfold tile
  cases exceptional j <;> cases b <;> rfl

theorem tile_head (j : ℕ) (b : Bool) : (emit true (tile j b))[0]? = some b := by
  unfold tile
  cases exceptional j <;> cases b <;> rfl

namespace Table

variable {α : Type} [DecidableEq α] (T : Table α)

def waveInst (j : ℕ) : Word :=
  (range (width j * T.g)).flatMap fun k => tile j (T.lookup j k)

def wave (j : ℕ) : Word := emit true (T.waveInst j)

theorem waveInst_length (j : ℕ) :
    (T.waveInst j).length = width j * weight j * T.g := by
  rw [waveInst, uniform_length (m := weight j) (fun _ => tile_length _ _), length_range,
    ← Nat.mul_assoc, Nat.mul_comm (weight j)]

theorem wave_eq (j : ℕ) :
    T.wave j = (range (width j * T.g)).flatMap fun k => emit true (tile j (T.lookup j k)) := by
  rw [wave, waveInst, emit, flatMap_assoc]
  rfl

theorem wave_length (j : ℕ) : (T.wave j).length = width j * T.h := by
  rw [wave_eq, uniform_length (m := 16) (fun _ => tile_size _ _), length_range, h,
    Nat.mul_left_comm]

theorem wave_at {j k : ℕ} (hk : k < width j * T.g) :
    (T.wave j)[16*k]? = some (T.lookup j k) := by
  obtain ⟨ys, he⟩ := split_flat (fun z => emit true (tile j (T.lookup j z))) hk
  rw [wave_eq, he, get_inside (i := 0) (by rw [tile_size]; decide)
    (by rw [uniform_length (m := 16) (fun _ => tile_size _ _), length_range, Nat.add_zero]),
    tile_head]

end Table

end UTMs.Binary14.Counter

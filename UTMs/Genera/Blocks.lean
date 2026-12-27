module

public import UTMs.Genera.Basic

/-!
# Encoding Genera Tag symbols as Grill Tag blocks

The forward block `E` carries a parent. The two forms of the reverse block
`D` carry the left and right children. They have the same length but align
their middle grill with different runs of the program.
-/

@[expose] public section

namespace UTMs.Genera

open List Grill

variable {α : Type} [DecidableEq α]

namespace Grammar

variable (G : Grammar α)

def rank (y : α) : ℕ := G.letters.idxOf y

theorem rank_lt (y : α) : G.rank y < G.letters.length :=
  idxOf_lt_length_iff.mpr (G.covers y)

@[simp] theorem letter_rank (y : α) : G.letters[G.rank y]? = some y :=
  getElem?_idxOf (G.covers y)

def a := 28 * (G.letters.length + 1)

omit [DecidableEq α] in
theorem a_ge : 28 ≤ G.a := by unfold a; omega
omit [DecidableEq α] in
theorem a_even : G.a % 2 = 0 := by unfold a; omega

def u (y : α) := 14 * G.rank y + 7

def v (y : α) := 3 * G.a - 14 * G.rank y - 10

theorem uv (y : α) : G.u y + G.v y + 3 = 3 * G.a := by
  have := G.rank_lt y
  unfold u v a
  omega

def z (y : α) :=
  if y = G.stop then 3 * G.a / 2 else if G.width y then 0 else 7 * G.a

end Grammar

def triple (u x k y v : ℕ) : List Bool :=
  zeros u ++ grill x ++ grill k ++ grill y ++ zeros v

theorem length_triple (u x k y v : ℕ) :
    (triple u x k y v).length = u + 2*x + 2*k + 2*y + v + 3 := by
  simp only [triple, length_append, length_zeros, length_grill]
  omega

/-- If the variable grills hit only zero runs, just the central band matters. -/
theorem emit_triple (f : ℕ → ℕ) (i u x k y v : ℕ)
    (h : ∀ n, n % 2 = 0 → f n = 0) (hi : i % 2 = 0) (hu : u % 2 = 1) :
    emit f i (triple u x k y v) =
      zeros x ++ bandOutput f (i + u + 2*x + 2) k ++ zeros y := by
  simp only [triple, emit_append, emit_zeros, emit_grill, length_append, length_zeros,
    length_grill, nil_append, append_nil]
  rw [bandOutput_zeros (k := x) (by intros; apply h; omega),
      bandOutput_zeros (k := y) (by intros; apply h; omega)]
  rw [show i + (u + (2*x+1)) + 1 = i + u + 2*x + 2 by omega]

namespace Grammar

variable (G : Grammar α)

/-- Forward block. The third grill has `a - 4` ones. -/
def E (y : α) :=
  triple (G.u y) (G.a-3) 7 (G.a-4) (G.v y + G.z y)

/-- Reverse block. The side bit is false for L and true for R. -/
def D (side : Bool) (y : α) :=
  triple (if side then 1 else G.a-3) (G.u y) 3 (G.v y + G.z y) (if side then G.a-4 else 0)

@[simp] theorem length_E (y : α) : (G.E y).length = 7 * G.a + G.z y := by
  rw [E, length_triple]
  have := G.a_ge
  have := G.uv y
  omega

@[simp] theorem length_D (side : Bool) (y : α) :
    (G.D side y).length = 7 * G.a + 2 * G.z y := by
  rw [D, length_triple]
  have := G.a_ge
  have := G.uv y
  cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

def forward (ys : List α) := ys.flatMap G.E

def reverseBlocks (ys : List (Bool × α)) :=
  ys.flatMap fun (side, y) => G.D side y

theorem forward_ne_nil {ys : List α} (hy : ys ≠ []) : G.forward ys ≠ [] := by
  obtain ⟨y, ys, rfl⟩ := exists_cons_of_ne_nil hy
  intro he
  have := congrArg List.length he
  simp only [forward, flatMap_cons, length_append, length_E, length_nil] at this
  have := G.a_ge
  omega

end Grammar

/-- Mark the two children of each parent with their sides. -/
def sided (ps : List (α × α)) : List (Bool × α) :=
  ps.flatMap fun (f, g) => [(false, f), (true, g)]

omit [DecidableEq α] in
@[simp] theorem map_snd_sided (ps : List (α × α)) :
    (sided ps).map Prod.snd = flattenPairs ps := by
  induction ps with
  | nil => rfl
  | cons pair ps ih => exact congrArg (pair.1 :: pair.2 :: ·) ih

end UTMs.Genera

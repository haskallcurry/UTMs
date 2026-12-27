module

public import UTMs.Genera.Blocks

/-!
# The cyclic program for a finite grammar

Each half has two reverse bands and one forward band. The tests on the
offsets below implement the three rows of the run table, with all other
positions, including all even positions, set to zero.
-/

@[expose] public section

namespace UTMs.Genera.Grammar

open List Grill

variable {α : Type} (G : Grammar α)

def base (p : Bool) : ℕ := if p then 7*G.a else 0

theorem base_even (p : Bool) : G.base p % 2 = 0 := by
  have := G.a_even
  cases p <;> simp only [base, Bool.false_eq_true, ↓reduceIte]; omega

/-- Entries relative to the first special run of an L or R block. -/
def reverseBand (a : ℕ) : ℕ → ℕ
  | 0 => a-3
  | 2 => 7
  | 4 => a-4
  | _ => 0

variable [DecidableEq α]

/-- Entries relative to the first special run of an E block. -/
def forwardBand (p : Bool) (y : α) (j : ℕ) : ℕ :=
  let (f, g) := G.children p y
  match j with
  | 0 => G.u f
  | 2 => 3
  | 4 => G.v f + G.z f
  | 8 => G.u g
  | 10 => 3
  | 12 => G.v g + G.z g
  | _ => 0

def reverseSlot (j : ℕ) :=
  if j / 28 < G.letters.length then reverseBand G.a (j % 28) else 0

def forwardSlot (p : Bool) (j : ℕ) :=
  G.letters[j / 14]?.elim 0 (fun y => G.forwardBand p y (j % 14))

def half (p : Bool) (j : ℕ) : ℕ :=
  if j % 2 = 0 then 0
  else if 17 ≤ j ∧ j < G.a then G.reverseSlot (j-17)
  else if G.a+13 ≤ j ∧ j < 2*G.a then G.reverseSlot (j-(G.a+13))
  else if 2*G.a+3 ≤ j ∧ j < 3*G.a then G.forwardSlot p (j-(2*G.a+3))
  else 0

def run (i : ℕ) : ℕ :=
  let j := i % (14*G.a)
  if j < 7*G.a then G.half false j else G.half true (j-7*G.a)

def program := (range (14*G.a)).map G.run

@[simp] theorem length_program : G.program.length = 14*G.a := by simp [program]

theorem program_ne_nil : G.program ≠ [] := by
  have := G.a_ge
  intro h
  have hl := G.length_program
  rw [h, length_nil] at hl
  omega

theorem realizes : Realizes G.program G.run := by
  apply realizes_range
  · have := G.a_ge; omega
  · intro i; simp [run]

theorem run_congr {i j : ℕ} (h : i ≡ j [MOD 14*G.a]) : G.run i = G.run j := by
  unfold run
  rw [show i % (14*G.a) = j % (14*G.a) from h]

theorem run_even (i : ℕ) (hi : i % 2 = 0) : G.run i = 0 := by
  have he : i % (14*G.a) % 2 = 0 := by
    rw [Nat.mod_mod_of_dvd _ (show 2 ∣ 14*G.a by omega), hi]
  have := G.a_even
  unfold run
  dsimp only
  split <;> rw [half, ite_eq_left (by omega)]

theorem run_at (p : Bool) (j : ℕ) (hj : j < 7*G.a) :
    G.run (G.base p + j) = G.half p j := by
  cases p <;> simp only [base, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, run] <;>
    rw [Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_left hj]
  · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Shifting a central band by `3a` misses all three bands in either half. -/
theorem run_shifted (p : Bool) (j : ℕ) (hj : j < 3*G.a) :
    G.run (G.base p + 3*G.a + j) = 0 := by
  rw [Nat.add_assoc, run_at _ _ _ (by omega), half]
  split_ifs <;> omega

def Epos (y : α) := 14*G.rank y + 2*G.a + 3
def Dpos (s : Bool) (y : α) := 28*G.rank y + (if s then 17 else G.a+13)

theorem Epos_lt (y : α) (t : ℕ) (ht : t < 7) : G.Epos y + 2*t < 3*G.a := by
  have := G.rank_lt y
  unfold Epos a
  omega

theorem Dpos_lt (s : Bool) (y : α) (t : ℕ) (ht : t < 3) : G.Dpos s y + 2*t < 2*G.a := by
  have := G.rank_lt y
  unfold Dpos a
  split <;> omega

theorem run_E (p : Bool) (y : α) (t : ℕ) (ht : t < 7) :
    G.run (G.base p + G.Epos y + 2*t) = G.forwardBand p y (2*t) := by
  have hl := G.Epos_lt y t ht
  have hpos : G.Epos y = 14*G.rank y + 2*G.a + 3 := rfl
  rw [Nat.add_assoc, run_at _ _ _ (by omega), half, ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), forwardSlot,
    show (G.Epos y + 2*t - (2*G.a+3)) / 14 = G.rank y by omega,
    show (G.Epos y + 2*t - (2*G.a+3)) % 14 = 2*t by omega, letter_rank]
  rfl

theorem run_D (p s : Bool) (y : α) (t : ℕ) (ht : t < 3) :
    G.run (G.base p + G.Dpos s y + 2*t) = reverseBand G.a (2*t) := by
  have hl := G.Dpos_lt s y t ht
  have hA : G.a = 28*(G.letters.length+1) := rfl
  have hy := G.rank_lt y
  rw [Nat.add_assoc, run_at _ _ _ (by omega), half]
  cases s <;> simp only [Dpos, Bool.false_eq_true, ↓reduceIte] at hl ⊢
  case' false => rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  case' true => rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  all_goals
    rw [reverseSlot, ite_eq_left (by omega)]
    congr 1
    omega

end UTMs.Genera.Grammar

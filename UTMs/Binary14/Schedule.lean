module

public import UTMs.Binary14.Counter

/-!
# Placing the 17 fixed words and 16 controls

All lengths here are in multiples of h. The small address displacement
will use less than one such unit. The open intervals in `covers_grid`
therefore leave enough room for every sample of a packet.
-/

@[expose] public section

namespace UTMs.Binary14.Counter

open List

/-- Location of each fixed word with all controls short, including the
one-unit initial address. Entry 17 is the cut just after the last word. -/
def base (j : ℕ) : ℕ :=
  [1,9,17,30,38,42,49,57,65,73,81,94,102,106,113,121,129,134][j]?.getD 0

def width (j : ℕ) : ℕ :=
  [7,7,12,7,3,6,7,7,7,7,12,7,3,6,7,7,5][j]?.getD 0

def start (a : Shift) (j : ℕ) : ℕ := base j + min j (8*a.code)

def control (a : Shift) (j : ℕ) : Bool := decide (8*a.code ≤ j)

def controlLen (a : Shift) (j : ℕ) : ℕ :=
  if j < 16 then (if control a j then 1 else 2) else 0

def exceptional (j : ℕ) : Bool := j == 0 || j == 1 || j == 4

def weight (j : ℕ) : ℕ := if exceptional j then 12 else 13

theorem start_zero (a : Shift) : start a 0 = 1 := by cases a <;> decide

theorem start_end (a : Shift) : start a 17 = 134 + 8*a.code := by cases a <;> decide

theorem start_next (a : Shift) {j : ℕ} (hj : j < 17) :
    start a (j+1) = start a j + width j + controlLen a j := by
  have h : ∀ i : Fin 17, start a (i.val+1) =
      start a i.val + width i.val + controlLen a i.val := by cases a <;> decide
  exact h ⟨j, hj⟩

theorem start_pos (a : Shift) {j : ℕ} (hj : j ≤ 17) : 0 < start a j := by
  have h : ∀ i : Fin 18, 0 < start a i.val := by cases a <;> decide
  exact h ⟨j, Nat.lt_succ_of_le hj⟩

/-- Every sample interval lies strictly inside one fixed word. This is a
finite arithmetic check, independent of the alphabet or lookup table. -/
theorem covers_grid (a : Shift) {n : ℕ} (hn : n < 17+a.code) :
    ∃ j : Fin 17, start a j.val < 8*n+4 ∧ 8*n+4 < start a j.val + width j.val := by
  have h : ∀ k : Fin 19, k.val < 17+a.code →
      ∃ j : Fin 17, start a j.val < 8*k.val+4 ∧ 8*k.val+4 < start a j.val + width j.val := by
    cases a <;> decide
  exact h ⟨n, by have := a.bound; omega⟩ hn

/-- Sample interval for child t when the old tail contains q units. -/
def grid (q t : ℕ) : ℕ := 17 + 18*t - q

theorem grid_lt {a : Shift} {q t : ℕ} (ht : t < countOut q a) :
    grid q t < 17+a.code := by
  unfold grid countOut at *
  omega

theorem grid_eq {q : ℕ} (hq : q < 18) (t : ℕ) :
    q*8 + (8 * grid q t + 4) = 144*t + 140 := by unfold grid; omega

def stripPrice (j : ℕ) : ℕ := width j * weight j + if j < 16 then 16 else 0

theorem fixed_cost : ((range 17).map stripPrice).sum = 1760 := by decide

end UTMs.Binary14.Counter

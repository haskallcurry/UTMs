module

public import UTMs.Binary14.Pass
public import UTMs.Genera.Basic

/-!
# Expanding a Genera Tag symbol over eighteen passes

A packet stores its letter, the current block length and its own index.
The first eighteen packets advance the counter by one each. On the last
pass the last nine do so as well if the letter has width one. The extra
wrap at the end of such a block prints a spacer between full blocks.
-/

@[expose] public section

namespace UTMs.Binary14.Expansion

open List Counter

inductive Item (α : Type)
  | cell (letter : α) (stage index : Fin 36)
  | space
  | drain
  deriving DecidableEq, Repr

open Item

variable {α : Type}

def digit (i : ℕ) : Fin 36 := ⟨i % 36, Nat.mod_lt _ (by decide)⟩

def part (x : α) (n i : ℕ) := cell x (digit n) (digit i)

def block (x : α) (n : ℕ) := (range n).map (part x n)

@[simp] theorem length_block (x : α) (n : ℕ) : (block x n).length = n := by simp [block]

def phase (p : Bool) : ℕ := if p then 9 else 0

def toggle (b : Bool) (n : ℕ) : Bool := b && n == 35

/-- Number of advancing packets strictly before index j. -/
def bumps (b : Bool) (n j : ℕ) :=
  min j 18 + if toggle b n then j - 26 else 0

def displacement (b : Bool) (n j : ℕ) : Shift :=
  if j < 18 ∨ (toggle b n ∧ 26 ≤ j) then .up else .same

def cursor (p b : Bool) (n j : ℕ) := (phase p + bumps b n j) % 18

/-- The first output index for the packet at j, including the extra
packets printed at all previous wraps. -/
def index (p b : Bool) (n j : ℕ) := j + (phase p + bumps b n j) / 18

theorem phase_lt (p : Bool) : phase p < 18 := by cases p <;> decide

theorem cursor_zero (p b : Bool) (n : ℕ) : cursor p b n 0 = phase p := by
  simp [cursor, bumps, Nat.mod_eq_of_lt (phase_lt p)]

theorem index_zero (p b : Bool) (n : ℕ) : index p b n 0 = 0 := by
  simp [index, bumps, Nat.div_eq_of_lt (phase_lt p)]

theorem cursor_distinct (b : Bool) (n j : ℕ) :
    cursor false b n j ≠ cursor true b n j := by
  unfold cursor
  simp only [phase, Bool.false_eq_true, ↓reduceIte]
  omega

theorem bumps_next (b : Bool) (n j : ℕ) :
    bumps b n (j+1) + 1 = bumps b n j + (displacement b n j).code := by
  unfold bumps displacement
  cases toggle b n <;> simp only [Bool.false_eq_true, false_and, or_false, true_and, ↓reduceIte]
  all_goals split <;> simp only [Shift.code] <;> omega

theorem cursor_next (p b : Bool) (n j : ℕ) :
    advance (cursor p b n j) (displacement b n j) = cursor p b n (j+1) := by
  unfold cursor advance
  have := bumps_next b n j
  omega

theorem index_next (p b : Bool) (n j : ℕ) :
    index p b n j + countOut (cursor p b n j) (displacement b n j) =
      index p b n (j+1) := by
  unfold index cursor countOut
  have := bumps_next b n j
  omega

theorem early (p b : Bool) {n : ℕ} (h : 18 ≤ n) (hn : n < 35) :
    cursor p b n n = phase p ∧ index p b n n = n+1 := by
  have ht : toggle b n = false := by simp [toggle, show n ≠ 35 by omega]
  simp only [cursor, index, bumps, ht, Bool.false_eq_true, ↓reduceIte]
  have := phase_lt p
  omega

theorem final_phase (p b : Bool) : cursor p b 35 35 = phase (p ^^ b) := by
  cases p <;> cases b <;> decide

theorem final_index (p b : Bool) : index p b 35 35 = 36 + (p && b).toNat := by
  cases p <;> cases b <;> decide

variable (G : Genera.Grammar α)

/-- The first 36 slots of the last pass are exactly the two children. -/
def slot (p : Bool) (x : α) (n k : ℕ) : Item α :=
  if n < 35 then part x (n+1) k
  else if k < 18 then part (G.children p x).1 18 k
  else if k < 36 then part (G.children p x).2 18 (k-18)
  else space

def alphabet : List (Item α) :=
  space :: drain :: G.letters.flatMap fun x =>
    (finRange 36).flatMap fun n => (finRange 36).map (cell x n)

theorem covered (a : Item α) : a ∈ alphabet G := by
  cases a with
  | space | drain => simp [alphabet]
  | cell x n i =>
    right; right
    exact mem_flatMap.mpr ⟨x, G.covers x, mem_flatMap.mpr
      ⟨n, mem_finRange _, mem_map.mpr ⟨i, mem_finRange _, rfl⟩⟩⟩

variable [DecidableEq α]

def move : Item α → Shift
  | space => .same
  | drain => .down
  | cell x n j =>
    if x = G.stop ∧ j.val = 0 then .same else displacement (G.width x) n j

def write : Item α → ℕ → ℕ → Item α
  | space, q, _ => if q = 0 ∨ q = 9 then space else drain
  | drain, _, _ => drain
  | cell x n j, q, t =>
    if x = G.stop ∧ j.val = 0 then drain
    else if q = cursor false (G.width x) n j then
      slot G false x n (index false (G.width x) n j + t)
    else if q = cursor true (G.width x) n j then
      slot G true x n (index true (G.width x) n j + t)
    else drain

def table : Table (Item α) := ⟨alphabet G, covered G, move G, write G⟩

theorem digit_val {n : ℕ} (hn : n < 36) : (digit n).val = n := Nat.mod_eq_of_lt hn

theorem move_part (x : α) {n j : ℕ} (hn : n < 36) (hj : j < n)
    (hx : ¬(x = G.stop ∧ j = 0)) :
    (table G).move (part x n j) = displacement (G.width x) n j := by
  simp only [table, move, part, digit_val hn, digit_val (lt_trans hj hn), hx, ↓reduceIte]

theorem write_part (p : Bool) (x : α) {n j : ℕ} (t : ℕ)
    (hn : n < 36) (hj : j < n) (hx : x ≠ G.stop) :
    (table G).write (part x n j) (cursor p (G.width x) n j) t =
      slot G p x n (index p (G.width x) n j + t) := by
  cases p <;> simp [table, write, part, digit_val hn, digit_val (lt_trans hj hn), hx,
    (cursor_distinct (G.width x) n j).symm]

end UTMs.Binary14.Expansion

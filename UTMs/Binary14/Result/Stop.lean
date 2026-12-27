module

public import UTMs.Binary14.Result.Delay

/-!
# Encoding the last generation

The stop is the first letter. It omits its first increment, so the
remaining blocks see a displaced counter. A marked block charges two
extra steps. The stop itself corrects for the initial phase and records
the scanned bit in the low bit of the result.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open List Counter
open Expansion (phase)

def off (p : Bool) := (phase p + 17) % 18

def startPos (p first : Bool) := if first then phase p else off p

def pos (p first : Bool) (j : ℕ) :=
  if first ∧ j = 0 then phase p else (off p + j) % 18

def firstSlot (p first : Bool) (j : ℕ) :=
  j + (startPos p first + (if first then j-1 else j))/18

def shift (first : Bool) (j : ℕ) : Shift :=
  if first ∧ j = 0 then .same else .up

def outSize (p first : Bool) := if first then 18 + p.toNat else 19

theorem limits (p first : Bool) :
    pos p first 0 = startPos p first ∧ firstSlot p first 0 = 0 ∧
    pos p first 18 = off p ∧ firstSlot p first 18 = outSize p first := by
  cases p <;> cases first <;> decide

theorem at_step (p first : Bool) {i : ℕ} (hi : i < 18) :
    advance (pos p first i) (shift first i) = pos p first (i+1) ∧
    firstSlot p first i + countOut (pos p first i) (shift first i) = firstSlot p first (i+1) := by
  have ht : ∀ j : Fin 18,
      advance (pos p first j) (shift first j) = pos p first (j.val+1) ∧
      firstSlot p first j + countOut (pos p first j) (shift first j) =
        firstSlot p first (j.val+1) := by cases p <;> cases first <;> decide
  exact ht ⟨i, hi⟩

theorem invalid (p b : Bool) (j : ℕ) : (off p + j)%18 ≠ incoming b .up j := by
  cases p <;> cases b <;> simp only [off, phase, incoming, Bool.false_eq_true, ↓reduceIte] <;> omega

variable {α : Type}

def extra (p first marked : Bool) : Fin 19 :=
  if first then fee (phase p) else if marked then 2 else 0

def payment (d : Fin 19) (i : ℕ) : Item α := .delay (if i = 0 then d else 0)

def payments (p first marked : Bool) : List (Item α) :=
  (range (outSize p first)).map (payment (extra p first marked))

theorem total_payments (p first b : Bool) :
    total (payments (α := α) p first b) = 18 * outSize p first + (extra p first b).val := by
  have h (n : ℕ) (d : Fin 19) :
      total ((range (n+1)).map (payment (α := α) d)) = 18 * (n+1) + d.val := by
    induction n with
    | zero =>
      change 18 + d.val + 0 = 18 * 1 + d.val
      omega
    | succ n ih =>
      rw [range_succ, map_append, map_singleton, total_append, ih]
      rw [payment, ite_eq_right (by omega)]
      change _ + (18 + 0 + 0) = _
      omega
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show outSize p first ≠ 0 by unfold outSize; split <;> omega)
  rw [payments, hn]; exact h n _

theorem payments_delays (p first b : Bool) : Delays (payments (α := α) p first b) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  exact ⟨_, rfl⟩

variable (G : Genera.Grammar α) (mark : α → Bool) [DecidableEq α]

omit [DecidableEq α] in
theorem on_displaced (e : Entry α) (p first : Bool) (i t : ℕ)
    (h : ¬(first ∧ i = 0)) (hl : e.long = false) :
    shortWrite e false i (pos p first i) t =
      payment (extra p first e.marked) (firstSlot p first i + t) := by
  simp only [shortWrite, hl, show mode false false = .up from rfl, pos, ite_eq_right h,
    ite_eq_right (invalid p false i), ite_eq_right (invalid p true i), final_delay, payment]
  by_cases hi : i = 0
  · subst i
    have hf : first = false := by cases first <;> simp_all
    rw [hf, (limits p false).2.1, Nat.zero_add]
    cases e.marked <;> by_cases ht : t = 0 <;> simp [extra, ht]
  · have hn : firstSlot p first i + t ≠ 0 := by unfold firstSlot; omega
    rw [ite_eq_right hn]
    simp [hi]

theorem break_block (e : Entry α) (p first : Bool) (hl : e.long = false)
    (hf : first = true ↔ e.letter = G.stop) :
    Pass (table G mark) (startPos p first) (block false e)
      (payments p first e.marked) (off p) := by
  obtain ⟨h₀, hi₀, h₁, hi₁⟩ := limits p first
  have hh : ∀ i < 18,
      advance (pos p first i) ((table G mark).move (small e false i)) = pos p first (i+1) ∧
      firstSlot p first i + countOut (pos p first i) ((table G mark).move (small e false i)) =
        firstSlot p first (i+1) ∧
      ∀ t, (table G mark).write (small e false i) (pos p first i) t =
        payment (extra p first e.marked) (firstSlot p first i + t) := by
    intro i hi
    have hv : (smallIndex i).val = i := Nat.mod_eq_of_lt (by omega)
    have hm : (table G mark).move (small e false i) = shift first i := by
      simp only [table, move, small, hv, hl, true_and, ← hf, shift, change, hi, ↓reduceIte]
      rfl
    rw [hm]
    obtain ⟨hu, hv'⟩ := at_step p first hi
    refine ⟨hu, hv', ?_⟩
    intro t
    simp only [table, write, small, hv, true_and, ← hf]
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      rw [hi₀, Nat.zero_add]
      rfl
    · exact on_displaced e p first i t (by assumption) hl
  have hr := assemble _ _ _ _ hi₀ hh
  rw [h₀, h₁, hi₁] at hr
  rw [block, hl, size_first]
  exact hr

end UTMs.Binary14.Result

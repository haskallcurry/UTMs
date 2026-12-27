module

public import UTMs.Binary14.Generation

/-!
# Displacing the counter

A stop omits one increment. For each packet index the two normal
counter positions are nine apart, so a displacement by one is always
detected. The original displacement of each subsequent packet remains
in force while its output is replaced with drain packets.
-/

@[expose] public section

namespace UTMs.Binary14.Expansion

open List Counter Item StateTransition

variable {α : Type} [DecidableEq α] (G : Genera.Grammar α)

/-- Every drain step subtracts one from 18 times the queue length plus
the counter. This also covers a backward wrap on the last packet. -/
theorem halt_drain (n q : ℕ) :
    Halts (table G).tick ⟨q, replicate n drain⟩ := by
  cases n with
  | zero => exact halts_now rfl
  | succ n =>
    have he : (table G).out drain q = replicate (countOut q .down) drain := by
      rw [Table.out, show (table G).write drain q = fun _ => drain by rfl, map_const', length_range]
      rfl
    refine halts_of_reaches (.single ?_) (halt_drain (n + countOut q .down) (advance q .down))
    rw [replicate_succ, Table.tick, he, replicate_append_replicate]
    rfl
termination_by 18*n + q
decreasing_by
  have he := advance_count q .down
  rw [Shift.code] at he
  omega

def off (p : Bool) := (phase p + 17) % 18

theorem displaced_space (p : Bool) :
    Pass (table G) (off p) [space] [drain] (off p) := by
  have h := Pass.single (table G) space (off p)
  have he : (table G).out space (off p) = [drain] := by
    cases p <;> simp [Table.out, table, write, move, off, phase, countOut, Shift.code]
  have hq : advance (off p) ((table G).move space) = off p := by
    cases p <;> simp [advance, table, move, off, phase, Shift.code]
  rwa [he, hq] at h

def shifted (p b : Bool) (n i : ℕ) := (cursor p b n i + 17) % 18

theorem shifted_ne (p p' b : Bool) (n i : ℕ) :
    shifted p b n i ≠ cursor p' b n i := by
  cases p <;> cases p' <;>
    simp only [shifted, cursor, phase, Bool.false_eq_true, ↓reduceIte] <;> omega

/-- Only the first packet of the stop block itself is still on phase. -/
def broken (p : Bool) (x : α) (n i : ℕ) :=
  if x = G.stop ∧ i = 0 then phase p else shifted p (G.width x) n i

theorem broken_write (p : Bool) (x : α) {n j : ℕ} (hn : n < 36) (hj : j < n) :
    (table G).out (part x n j) (broken G p x n j) =
      replicate (countOut (broken G p x n j) ((table G).move (part x n j))) drain := by
  have hw : (table G).write (part x n j) (broken G p x n j) = fun _ => drain := by
    funext t
    by_cases h : x = G.stop ∧ j = 0
    · simp only [table, write, part, digit_val hn, digit_val (lt_trans hj hn), ite_eq_left h]
    · simp only [table, write, part, digit_val hn, digit_val (lt_trans hj hn), broken,
        ite_eq_right h, ite_eq_right (shifted_ne p false _ _ _),
        ite_eq_right (shifted_ne p true _ _ _)]
  rw [Table.out, hw, map_const', length_range]

theorem broken_next (p : Bool) (x : α) {n j : ℕ} (hn : n < 36) (hj : j < n) :
    advance (broken G p x n j) ((table G).move (part x n j)) = broken G p x n (j+1) := by
  by_cases h : x = G.stop ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := h
    have hc : bumps (G.width G.stop) n 1 = 1 := by simp [bumps]
    simp only [broken, table, move, part, digit_val (lt_trans hj hn),
      shifted, cursor, hc, and_self, ↓reduceIte, Nat.succ_ne_zero, and_false]
    have := phase_lt p
    rw [advance, Shift.code]; omega
  · rw [move_part G x hn hj h, broken, ite_eq_right h, broken,
      ite_eq_right (by simp), shifted, shifted, ← cursor_next]
    unfold advance
    omega

theorem broken_prefix (p : Bool) (x : α) {n : ℕ} (hn : n < 36) (k : ℕ) (hk : k ≤ n) :
    ∃ m, Pass (table G) (broken G p x n 0) ((range k).map (part x n))
      (replicate m drain) (broken G p x n k) := by
  induction k with
  | zero => exact ⟨0, .nil _⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih (by omega)
    have h := hm.append (Pass.single (table G) (part x n k) (broken G p x n k))
    rw [broken_write G p x hn hk, replicate_append_replicate, broken_next G p x hn hk] at h
    rw [range_succ, map_append, map_singleton]
    exact ⟨_, h⟩

theorem broken_block (p : Bool) (x : α) {n : ℕ} (h : 18 ≤ n) (hn : n < 35) :
    ∃ m, Pass (table G) (if x = G.stop then phase p else off p)
      (block x n) (replicate m drain) (off p) := by
  obtain ⟨m, hm⟩ := broken_prefix G p x (n := n) (by omega) n le_rfl
  simp only [broken, and_true, shifted, cursor_zero, (early p (G.width x) h hn).1,
    show n ≠ 0 by omega, and_false, ↓reduceIte] at hm
  exact ⟨m, hm⟩

end UTMs.Binary14.Expansion

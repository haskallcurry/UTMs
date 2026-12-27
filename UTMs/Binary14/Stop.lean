module

public import UTMs.Binary14.Drain

/-!
# Termination after one stop

First process the ordinary prefix. The stop displaces the remaining
blocks and, on their next visit, the blocks printed by that prefix.
All that remains in the queue is a finite list of drain packets.
-/

@[expose] public section

namespace UTMs.Binary14.Expansion.Row

open List Counter Item StateTransition

variable {α : Type} [DecidableEq α] {G : Genera.Grammar α}
variable {n : ℕ} {xs : List α} {us : List (Item α)}

theorem displaced (h : Row n xs us) (p : Bool) (hn : 18 ≤ n) (ht : n < 35)
    (hx : G.stop ∉ xs) :
    ∃ k, Pass (table G) (off p) us (replicate k drain) (off p) := by
  induction h with
  | nil => exact ⟨0, .nil _⟩
  | spacer _ ih =>
    obtain ⟨k, hk⟩ := ih hx
    refine ⟨k+1, ?_⟩
    rw [replicate_succ]
    exact (displaced_space G p).append hk
  | letter x _ ih =>
    rw [mem_cons, not_or] at hx
    obtain ⟨k, hk⟩ := ih hx.2
    obtain ⟨m, hm⟩ := broken_block G p x hn ht
    rw [ite_eq_right (Ne.symm hx.1)] at hm
    refine ⟨m+k, ?_⟩
    rw [replicate_add]
    exact hm.append hk

theorem locate (h : Row n xs us) (hc : count G.stop xs = 1) :
    ∃ l r a b, Row n l a ∧ Row n r b ∧ G.stop ∉ l ∧ G.stop ∉ r ∧
      us = a ++ (block G.stop n ++ b) := by
  induction h with
  | nil => cases hc
  | spacer _ ih =>
    obtain ⟨l, r, a, b, hl, hr, h₁, h₂, rfl⟩ := ih hc
    exact ⟨_, _, _, _, .spacer hl, hr, h₁, h₂, rfl⟩
  | @letter x ys vs h ih =>
    by_cases he : x = G.stop
    · subst x
      rw [count_cons_self] at hc
      exact ⟨_, _, _, _, .nil, h, not_mem_nil, count_eq_zero.mp (by omega), rfl⟩
    · rw [count_cons_of_ne he] at hc
      obtain ⟨l, r, a, b, hl, hr, h₁, h₂, rfl⟩ := ih hc
      refine ⟨_, _, _, _, .letter x hl, hr, ?_, h₂, ?_⟩
      · exact fun hz => (mem_cons.mp hz).elim (Ne.symm he) h₁
      · rw [append_assoc]

theorem stop (h : Row 18 xs us) (p : Bool) (hc : count G.stop xs = 1) :
    Halts (table G).tick ⟨phase p, us⟩ := by
  obtain ⟨l, r, a, b, hl, hr, h₁, h₂, rfl⟩ := h.locate hc
  obtain ⟨a', ha', hp⟩ := hl.expand p le_rfl (by decide) h₁
  obtain ⟨k, hk⟩ := broken_block G p G.stop (n := 18) le_rfl (by decide)
  rw [ite_eq_left rfl] at hk
  obtain ⟨m, hm⟩ := hr.displaced p le_rfl (by decide) h₂
  obtain ⟨s, hs⟩ := ha'.displaced p (by decide) (by decide) h₁
  apply halts_of_reaches (hp.append (hk.append hm)).turn
  apply halts_of_reaches (hs.reach _)
  rw [replicate_append_replicate, replicate_append_replicate]
  exact halt_drain G _ _

end UTMs.Binary14.Expansion.Row

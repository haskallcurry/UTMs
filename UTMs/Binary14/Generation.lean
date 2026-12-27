module

public import UTMs.Binary14.BlockPass

/-!
# The eighteen passes of one generation

Spacers can occur at either end or between any two blocks. They remain
at block boundaries when the rest of the queue expands.
-/

@[expose] public section

namespace UTMs.Binary14.Expansion

open List Counter Item StateTransition

variable {α : Type}

inductive Row (n : ℕ) : List α → List (Item α) → Prop
  | nil : Row n [] []
  | spacer {xs us} : Row n xs us → Row n xs (space :: us)
  | letter (x : α) {xs us} : Row n xs us → Row n (x :: xs) (block x n ++ us)

namespace Row

variable {n : ℕ} {xs ys : List α} {us vs : List (Item α)}

theorem start (n : ℕ) (xs : List α) : Row n xs (xs.flatMap fun x => block x n) := by
  induction xs with
  | nil => exact .nil
  | cons x _ ih => exact .letter x ih

theorem append (h : Row n xs us) (g : Row n ys vs) : Row n (xs ++ ys) (us ++ vs) := by
  induction h with
  | nil => exact g
  | spacer _ ih => exact .spacer ih
  | letter x _ ih => rw [append_assoc]; exact .letter x ih

theorem nonempty (h : Row n xs us) (hn : 0 < n) (hx : xs ≠ []) : us ≠ [] := by
  cases h with
  | nil => contradiction
  | spacer => simp
  | letter x =>
    intro he
    have := congrArg List.length he
    rw [length_append, length_block, length_nil] at this
    omega

variable {G : Genera.Grammar α} [DecidableEq α]

theorem expand (h : Row n xs us) (p : Bool) (hn : 18 ≤ n) (ht : n < 35)
    (hx : G.stop ∉ xs) :
    ∃ vs, Row (n+1) xs vs ∧ Pass (table G) (phase p) us vs (phase p) := by
  induction h with
  | nil => exact ⟨[], .nil, .nil _⟩
  | spacer _ ih =>
    obtain ⟨vs, hv, hp⟩ := ih hx
    exact ⟨_, .spacer hv, (Expansion.spacer G p).append hp⟩
  | letter x _ ih =>
    rw [mem_cons, not_or] at hx
    obtain ⟨vs, hv, hp⟩ := ih hx.2
    exact ⟨_, .letter x hv, (grow G x p hn ht (Ne.symm hx.1)).append hp⟩

theorem split (h : Row 35 xs us) (p : Bool) (hx : G.stop ∉ xs) :
    ∃ vs, Row 18 (Genera.next G p xs) vs ∧
      Pass (table G) (phase p) us vs (phase (Genera.advance G p xs)) := by
  induction h generalizing p with
  | nil => exact ⟨_, .nil, .nil _⟩
  | spacer _ ih =>
    obtain ⟨vs, hv, hp⟩ := ih p hx
    exact ⟨_, .spacer hv, (Expansion.spacer G p).append hp⟩
  | @letter x xs us _ ih =>
    rw [mem_cons, not_or] at hx
    obtain ⟨vs, hv, hp⟩ := ih (p ^^ G.width x) hx.2
    refine ⟨_, ?_, (children G x p (Ne.symm hx.1)).append hp⟩
    rw [Genera.next_cons, append_assoc, append_assoc]
    apply Row.letter
    apply Row.letter
    split
    · exact .spacer hv
    · exact hv

theorem to_last {n : ℕ} {us : List (Item α)} (h : Row n xs us) (p : Bool) (hn : 18 ≤ n) (ht : n ≤ 35)
    (hx : G.stop ∉ xs) :
    ∃ vs, Row 35 xs vs ∧ Reaches (table G).tick ⟨phase p, us⟩ ⟨phase p, vs⟩ := by
  by_cases he : n = 35
  · subst n; exact ⟨_, h, .refl⟩
  obtain ⟨u, hu, hp⟩ := h.expand p hn (by omega) hx
  obtain ⟨v, hv, hr⟩ := to_last hu p (by omega) (by omega) hx
  exact ⟨_, hv, hp.turn.trans hr⟩
termination_by 35 - n

theorem generation (h : Row 18 xs us) (p : Bool) (hne : xs ≠ []) (hx : G.stop ∉ xs) :
    ∃ vs, Row 18 (Genera.next G p xs) vs ∧ Reaches₁ (table G).tick
      ⟨phase p, us⟩ ⟨phase (Genera.advance G p xs), vs⟩ := by
  obtain ⟨w, hw, hr⟩ := h.to_last p le_rfl (by decide) hx
  obtain ⟨v, hv, hp⟩ := hw.split p hx
  exact ⟨_, hv, (hp.cycle (hw.nonempty (by decide) hne)).trans_right hr⟩

end Row

end UTMs.Binary14.Expansion

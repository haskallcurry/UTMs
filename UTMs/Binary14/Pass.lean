module

public import UTMs.Binary14.Counter

/-!
# Reading a finite prefix of the packet queue
-/

@[expose] public section

namespace UTMs.Binary14.Counter

open List StateTransition

variable {α : Type}

inductive Pass (T : Table α) : ℕ → List α → List α → ℕ → Prop
  | nil (q : ℕ) : Pass T q [] [] q
  | cons {q r : ℕ} (x : α) {xs ys} :
      Pass T (advance q (T.move x)) xs ys r →
      Pass T q (x :: xs) (T.out x q ++ ys) r

namespace Pass

variable {T : Table α} {q r s : ℕ} {u v u' v' : List α}

theorem single (T : Table α) (x : α) (q : ℕ) :
    Pass T q [x] (T.out x q) (advance q (T.move x)) := by
  simpa only [append_nil] using (cons (T := T) (q := q) x (nil _))

theorem append (h : Pass T q u v r) (g : Pass T r u' v' s) :
    Pass T q (u ++ u') (v ++ v') s := by
  induction h with
  | nil => exact g
  | cons x _ ih => rw [cons_append, append_assoc]; exact cons x (ih g)

theorem run (h : Pass T q u v r) (xs : List α) (hu : u ≠ []) :
    Reaches₁ T.tick ⟨q, u ++ xs⟩ ⟨r, xs ++ v⟩ := by
  induction h generalizing xs with
  | nil => contradiction
  | @cons q r x u v h ih =>
    cases u with
    | nil =>
      cases h
      rw [append_nil]
      exact .single rfl
    | cons a u =>
      have t := ih (xs ++ T.out x q) (by simp)
      rw [append_assoc] at t
      exact .head (by rw [cons_append, Table.tick, append_assoc]; rfl) t

theorem reach (h : Pass T q u v r) (xs : List α) :
    Reaches T.tick ⟨q, u ++ xs⟩ ⟨r, xs ++ v⟩ := by
  by_cases hu : u = []
  · subst u; cases h; rw [append_nil]; exact .refl
  · exact (h.run xs hu).to_reflTransGen

theorem cycle (h : Pass T q u v r) (hu : u ≠ []) :
    Reaches₁ T.tick ⟨q, u⟩ ⟨r, v⟩ := by
  simpa only [append_nil, nil_append] using h.run [] hu

theorem turn (h : Pass T q u v r) :
    Reaches T.tick ⟨q, u⟩ ⟨r, v⟩ := by
  simpa only [append_nil, nil_append] using h.reach []

end Pass

end UTMs.Binary14.Counter

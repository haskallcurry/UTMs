module

public import UTMs.Binary14.Result.Generation

/-!
# Draining a queue of delays in an exact number of steps

The current counter plus the sum of 18+d for all remaining delays d
drops by one per step. The last deletion leaves the counter at 17.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open List Counter

variable {α : Type}

def debt : Item α → ℕ
  | .delay d => 18 + d.val
  | _ => 0

def total (xs : List (Item α)) := (xs.map debt).sum

def Delays (xs : List (Item α)) : Prop := ∀ x ∈ xs, ∃ d, x = .delay d

theorem total_append (xs ys : List (Item α)) : total (xs ++ ys) = total xs + total ys := by
  simp [total]

theorem delays_append {xs ys : List (Item α)} (hx : Delays xs) (hy : Delays ys) :
    Delays (xs ++ ys) := by
  intro x h
  exact (mem_append.mp h).elim (hx x) (hy x)

theorem delay_one (d : Fin 19) : Delays ([.delay d] : List (Item α)) := by
  intro x hx
  exact ⟨d, mem_singleton.mp hx⟩

variable (G : Genera.Grammar α) (mark : α → Bool) [DecidableEq α]

theorem delay_step (d : Fin 19) (q : ℕ) (hq : q < 18) :
    let T := table G mark
    let x := Item.delay d
    Delays (T.out x q) ∧
    advance q (T.move x) + total (T.out x q) + 1 = q + debt x := by
  have he : (table G mark).out (.delay d) q =
      replicate (countOut q (if d.val = 0 then .down else .same))
        (.delay ⟨d.val-1, by omega⟩) := by
    rw [Table.out, show (table G mark).write (.delay d) q =
      fun _ => .delay ⟨d.val-1, by omega⟩ from rfl, map_const', length_range]
    rfl
  dsimp only
  rw [he]
  refine ⟨?_, ?_⟩
  · intro x hx
    exact ⟨_, (mem_replicate.mp hx).2⟩
  · simp only [table, move, debt]
    by_cases hd : d.val = 0
    · rw [ite_eq_left hd]
      by_cases h : q = 0
      · subst q; change 17 + 0 + 1 = 0 + (18 + d.val); omega
      · have ho : countOut q .down = 1 := by rw [countOut, Shift.code]; omega
        rw [ho]
        simp only [total, replicate_succ, replicate_zero, map_cons, map_nil, sum_cons,
          sum_nil, debt, advance, Shift.code]
        omega
    · rw [ite_eq_right hd]
      have ho : countOut q .same = 1 := by rw [countOut, Shift.code]; omega
      rw [ho]
      simp only [total, replicate_succ, replicate_zero, map_cons, map_nil, sum_cons,
        sum_nil, debt, advance, Shift.code]
      omega

theorem drain {xs : List (Item α)} {k q : ℕ} (h : Delays xs) (hq : q < 18)
    (ht : q + total xs = 17 + k) :
    runFor (table G mark).tick k ⟨q, xs⟩ = some ⟨17, []⟩ := by
  induction k generalizing q xs with
  | zero =>
    cases xs with
    | nil =>
      change q + 0 = 17 + 0 at ht
      rw [show q = 17 by omega]; rfl
    | cons x xs =>
      obtain ⟨d, rfl⟩ := h x mem_cons_self
      change q + ((18 + d.val) + total xs) = 17 + 0 at ht
      omega
  | succ k ih =>
    cases xs with
    | nil =>
      change q + 0 = 17 + (k+1) at ht
      omega
    | cons x xs =>
      obtain ⟨d, rfl⟩ := h x mem_cons_self
      obtain ⟨hy, he⟩ := delay_step G mark d q hq
      rw [runFor, Table.tick, Option.bind_some]
      apply ih (delays_append (fun x hx => h x (mem_cons_of_mem _ hx)) hy) (advance_lt _ _)
      rw [total_append]
      change q + (debt (.delay d : Item α) + total xs) = 17 + (k+1) at ht
      omega

end UTMs.Binary14.Result

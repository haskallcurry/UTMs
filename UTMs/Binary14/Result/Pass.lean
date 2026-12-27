module

public import UTMs.Binary14.Result.Controller

/-!
# Verifying each block of a pass
-/

@[expose] public section

namespace UTMs.Binary14.Result

open List Counter
open Expansion (phase cursor index digit displacement map_range_add)

variable {α : Type}

/-- Check a block by following the incoming counter and the first output
index at each of its packets. -/
theorem assemble {T : Table α} (f g : ℕ → α) (u v : ℕ → ℕ) {n : ℕ} (h : v 0 = 0)
    (step : ∀ i < n, advance (u i) (T.move (f i)) = u (i+1) ∧
      v i + countOut (u i) (T.move (f i)) = v (i+1) ∧
      ∀ t, T.write (f i) (u i) t = g (v i + t)) :
    Pass T (u 0) ((range n).map f) ((range (v n)).map g) (u n) := by
  induction n with
  | zero => rw [h]; exact .nil _
  | succ n ih =>
    obtain ⟨hu, hv, hw⟩ := step n (Nat.lt_succ_self n)
    have r := (ih (fun i hi => step i (by omega))).append (Pass.single T (f n) (u n))
    have hg : T.write (f n) (u n) = fun t => g (v n + t) := funext hw
    rw [Table.out, hg, hu, ← map_range_add, hv] at r
    rw [range_succ, map_append, map_singleton]
    exact r

theorem small_val {s : Shift} {i : ℕ} (hi : i < size s) : (smallIndex i).val = i := by
  apply Nat.mod_eq_of_lt
  cases s <;> simp only [size] at hi <;> omega

variable (G : Genera.Grammar α) (mark : α → Bool) [DecidableEq α]

theorem pass_small (e : Entry α) (p s : Bool) (hx : e.letter ≠ G.stop) :
    Pass (table G mark) (phase p) (block s e)
      ((range (resultSize (mode s e.long))).map (after_small e s)) (phase p) := by
  let a := mode s e.long
  have hh : ∀ i < size a,
      advance (incoming p a i) ((table G mark).move (small e s i)) = incoming p a (i+1) ∧
      place p a i + countOut (incoming p a i) ((table G mark).move (small e s i)) =
        place p a (i+1) ∧
      ∀ t, (table G mark).write (small e s i) (incoming p a i) t =
        after_small e s (place p a i + t) := by
    intro i hi
    have hw : (table G mark).move (small e s i) = change a i := by
      simp [table, move, small, hx, small_val hi, a]
    rw [hw]
    obtain ⟨hu, hv⟩ := next_index p hi
    refine ⟨hu, hv, ?_⟩
    intro t
    cases p <;> simp [table, write, small, hx, small_val hi, shortWrite, a, (incoming_ne _ _).symm]
  have hr := assemble _ _ _ _ (begin_block a p).2 hh
  rw [(begin_block a p).1, (balanced a p).1, (balanced a p).2] at hr
  exact hr

theorem pass_large (x : α) (p : Bool) {n : ℕ} (hn : n < 36) :
    Pass (table G mark) (phase p) (group n x)
      ((range (index p (G.width x) n n)).map (slot G mark p x n))
      (cursor p (G.width x) n n) := by
  let b := G.width x
  have hh : ∀ i < n,
      advance (cursor p b n i) ((table G mark).move (large x n i)) = cursor p b n (i+1) ∧
      index p b n i + countOut (cursor p b n i) ((table G mark).move (large x n i)) =
        index p b n (i+1) ∧
      ∀ t, (table G mark).write (large x n i) (cursor p b n i) t =
        slot G mark p x n (index p b n i + t) := by
    intro i hi
    have hw : (table G mark).move (large x n i) = displacement b n i := by
      simp only [table, move, large, Expansion.digit_val hn, Expansion.digit_val (hi.trans hn)]
      rfl
    rw [hw]
    refine ⟨Expansion.cursor_next _ _ _ _, Expansion.index_next _ _ _ _, ?_⟩
    intro t
    cases p <;> simp [table, write, large, Expansion.digit_val hn,
      Expansion.digit_val (hi.trans hn), b, (Expansion.cursor_distinct _ _ _).symm]
  have hr := assemble _ _ _ _ (Expansion.index_zero p b n) hh
  rw [Expansion.cursor_zero] at hr
  exact hr

theorem grow (x : α) (p : Bool) {n : ℕ} (h : 19 ≤ n) (hn : n < 35) :
    Pass (table G mark) (phase p) (group n x) (group (n+1) x) (phase p) := by
  have t := pass_large G mark x p (n := n) (by omega)
  obtain ⟨hc, hi⟩ := Expansion.early p (G.width x) (by omega) hn
  have hs : slot G mark p x n = large x (n+1) := by funext k; simp [slot, hn]
  rw [hc, hi, hs] at t
  exact t

omit [DecidableEq α] in
theorem child_slots (x : α) (p : Bool) :
    (range (index p (G.width x) 35 35)).map (slot G mark p x 35) =
      block false (leftChild G mark p x) ++ block false (rightChild G p x) := by
  rw [Expansion.final_index, block, block, size_first, size_first]
  change (range (36 + (p && G.width x).toNat)).map (slot G mark p x 35) =
    (range 18).map _ ++ (range (18 + (p && G.width x).toNat)).map _
  rw [show 36 + (p && G.width x).toNat = 18 + (18 + (p && G.width x).toNat) by omega,
    map_range_add]
  apply congrArg₂ (· ++ ·)
  · apply map_congr_left
    intro k hk
    simp [slot, mem_range.mp hk]
  · apply map_congr_left
    intro k _
    simp [slot, show ¬18+k < 18 by omega]

theorem split_block (x : α) (p : Bool) :
    Pass (table G mark) (phase p) (group 35 x)
      (block false (leftChild G mark p x) ++ block false (rightChild G p x))
      (phase (p ^^ G.width x)) := by
  have h := pass_large G mark x p (n := 35) (by decide)
  rw [Expansion.final_phase, child_slots] at h
  exact h

end UTMs.Binary14.Result

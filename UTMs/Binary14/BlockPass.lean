module

public import UTMs.Binary14.Expansion

/-!
# Each block prints its slots in order
-/

@[expose] public section

namespace UTMs.Binary14.Expansion

open List Counter Item

variable {α : Type} (G : Genera.Grammar α)

/-- Split a list of consecutive slots at the first new output index. -/
theorem map_range_add {β : Type} (f : ℕ → β) (m n : ℕ) :
    (range (m+n)).map f = (range m).map f ++ (range n).map (fun i => f (m+i)) := by
  rw [range_add, map_append, map_map]
  rfl

theorem child_slots (x : α) (p : Bool) :
    (range 36).map (slot G p x 35) =
      block (G.children p x).1 18 ++ block (G.children p x).2 18 := by
  rw [map_range_add _ 18 18]
  apply congrArg₂ (· ++ ·)
  · apply map_congr_left
    intro k hk
    have := mem_range.mp hk
    simp [slot, this]
  · apply map_congr_left
    intro k hk
    have := mem_range.mp hk
    simp [slot, show 18+k < 36 by omega]

theorem all_slots (x : α) (p : Bool) :
    (range (index p (G.width x) 35 35)).map (slot G p x 35) =
      block (G.children p x).1 18 ++ block (G.children p x).2 18 ++
        (if p && G.width x then [space] else []) := by
  rw [final_index, map_range_add, child_slots]
  cases p && G.width x <;> rfl

variable [DecidableEq α]

theorem pass_prefix (x : α) (p : Bool) {n : ℕ} (hn : n < 36)
    (hx : x ≠ G.stop) (k : ℕ) (hk : k ≤ n) :
    Pass (table G) (phase p) ((range k).map (part x n))
      ((range (index p (G.width x) n k)).map (slot G p x n)) (cursor p (G.width x) n k) := by
  induction k with
  | zero => rw [cursor_zero, index_zero]; exact .nil _
  | succ k ih =>
    have h := (ih (by omega)).append
      (Pass.single (table G) (part x n k) (cursor p (G.width x) n k))
    have hj : k < n := hk
    have hf : (table G).write (part x n k) (cursor p (G.width x) n k) =
        fun t => slot G p x n (index p (G.width x) n k + t) :=
      funext (fun t => write_part G p x t hn hj hx)
    rw [Table.out, hf, move_part G x hn hj (fun he => hx he.1), cursor_next,
      ← map_range_add, index_next] at h
    rw [range_succ, map_append, map_singleton]
    exact h

theorem grow (x : α) (p : Bool) {n : ℕ} (h : 18 ≤ n) (hn : n < 35) (hx : x ≠ G.stop) :
    Pass (table G) (phase p) (block x n) (block x (n+1)) (phase p) := by
  have t := pass_prefix G x p (n := n) (by omega) hx n le_rfl
  obtain ⟨hc, hi⟩ := early p (G.width x) h hn
  rw [hc, hi] at t
  have hs : slot G p x n = part x (n+1) := by funext k; simp [slot, hn]
  rw [hs] at t
  exact t

theorem children (x : α) (p : Bool) (hx : x ≠ G.stop) :
    Pass (table G) (phase p) (block x 35)
      (block (G.children p x).1 18 ++ block (G.children p x).2 18 ++
        (if p && G.width x then [space] else [])) (phase (p ^^ G.width x)) := by
  have t := pass_prefix G x p (n := 35) (by decide) hx 35 le_rfl
  rw [final_phase, all_slots] at t
  exact t

theorem spacer (p : Bool) :
    Pass (table G) (phase p) [space] [space] (phase p) := by
  have h := Pass.single (table G) space (phase p)
  have he : (table G).out space (phase p) = [space] := by
    cases p <;> simp [Table.out, table, write, move, phase, countOut, Shift.code]
  have hq : advance (phase p) ((table G).move space) = phase p := by
    cases p <;> simp [advance, table, move, phase, Shift.code]
  rw [he, hq] at h
  exact h

end UTMs.Binary14.Expansion

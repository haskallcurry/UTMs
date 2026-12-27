module

public import UTMs.Binary14.Dense.Book

/-!
# Worst-case printer space

The first stroke can start with either bit. Each additional stroke
requires both a zero and a one. Transposing the bits into planes
preserves the total number of ones.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact

namespace Stroke

def starts : List Stroke → ℕ
  | ⟨_+1,_⟩ :: _ => 1
  | _ => 0

theorem limits (w : Bits) :
    (pack w).length ≤ w.count false+1 ∧
    (pack w).length + starts (pack w) ≤ w.count true+1 := by
  induction w with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons b w ih =>
    rw [pack,foldr_cons,← pack]
    cases he : pack w with
    | nil => cases b <;> simp [push,starts]
    | cons h ps =>
      rw [he] at ih
      rcases h with ⟨_|i,j⟩ <;> cases b <;>
        simp [push,starts] at ih ⊢ <;> omega

theorem bounds (w : Bits) :
    2*(pack w).length ≤ w.length+2 ∧ (pack w).length ≤ w.count true+1 := by
  have he : w.count false + w.count true = w.length := by
    induction w with
    | nil => rfl
    | cons b xs ih => cases b <;> simp <;> omega
  have := limits w
  omega

end Stroke

theorem planes_count (xs : List Bits) (m : ℕ) (h : ∀ x ∈ xs, x.length = m) :
    (planes xs m).count true = (xs.map (List.count true)).sum := by
  rw [planes,count_flatMap]
  induction xs with
  | nil => simp [plane,Function.comp_def]
  | cons x xs ih =>
    have hx := h x mem_cons_self
    have hh := ih (fun u hu => h u (mem_cons_of_mem _ hu))
    have he : (range m).map (fun i => x[i]?.getD false) = x := by
      refine ext_getElem (by simp [hx]) ?_
      intro i _ hi
      simp [getElem?_eq_getElem hi]
    have hc : ((range m).map (fun i => if x[i]?.getD false == true then 1 else 0)).sum =
        x.count true := by
      have hy := congrArg (List.count true) he
      simp only [map_eq_flatMap,count_flatMap,Function.comp_def,count_cons,count_nil,
        Nat.zero_add] at hy
      rwa [map_eq_flatMap]
    simp only [Function.comp_def,plane,map_cons,count_cons,sum_cons] at hh ⊢
    rw [sum_map_add,hh,hc,Nat.add_comm]

variable {α : Type} (T : Rules α)

theorem piece_weight (l g : ℕ) :
    ((book T).piece l g).ink = ((answers T l g).map (List.count true)).sum := by
  rw [Piece.ink_eq,← Book.body,← Stroke.ink_ok,body_eq,planes_count]
  intro x hx
  obtain ⟨y,_,rfl⟩ := mem_map.mp hx
  exact column_length _ _ _

theorem piece_bounds (l g : ℕ) :
    let b := book T
    let r := b.piece l g
    2*r.size ≤ slots b.shape.k g*b.shape.n+2 ∧ r.size ≤ r.ink+1 := by
  dsimp only
  rw [Piece.size_eq,← Book.body,Piece.ink_eq,← Book.body,← Stroke.ink_ok,body_eq]
  have h := Stroke.bounds (planes (answers T l g) (slots (book T).shape.k g))
  rw [planes_length,answers_length] at h
  have hr : (book T).body l g = Stroke.pack (planes (answers T l g) (slots (book T).shape.k g)) := by
    simp only [book,Book.body,Book.piece,memo_eq,Piece.ofList]
    rfl
  rw [hr]
  exact h

end UTMs.Binary14.Dense

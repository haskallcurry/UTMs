module

public import UTMs.Binary14.Dense.Density

/-!
# Uniform bounds on the area and ink of a panel

The six middle groups contain just seven control bits per column.
Bound the address groups together by counting only their ones. This
saves counting unused columns twice, even in a table with no repeated
blocks at all.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact Motion.Columns

variable {α : Type} (T : Rules α)

theorem piece_ink (l g : ℕ) :
    ((book T).piece l g).ink ≤ slots (book T).shape.k g*(book T).shape.n := by
  rw [Piece.ink_eq,← Book.body,← Stroke.ink_ok,← fits T l g]
  exact count_le_length

theorem strip_ink (l : ℕ) : (book T).ink l ≤ (book T).addressWeight l+7*(book T).shape.n := by
  have h1 := piece_ink T l 1
  have h2 := piece_ink T l 2
  have h3 := piece_ink T l 3
  have h4 := piece_ink T l 4
  have h5 := piece_ink T l 5
  have h6 := piece_ink T l 6
  simp only [slots] at h1 h2 h3 h4 h5 h6
  rw [Book.ink, Book.addressWeight,show range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [map_cons,map_nil,sum_cons,sum_nil]
  omega

theorem strip_jobs (l : ℕ) :
    2*(book T).size l ≤ 2*(book T).addressWeight l+7*(book T).shape.n+36 := by
  have h0 := (piece_bounds T l 0).2
  have h1 := (piece_bounds T l 1).1
  have h2 := (piece_bounds T l 2).1
  have h3 := (piece_bounds T l 3).1
  have h4 := (piece_bounds T l 4).1
  have h5 := (piece_bounds T l 5).1
  have h6 := (piece_bounds T l 6).1
  have h7 := (piece_bounds T l 7).2
  simp only [slots] at h1 h2 h3 h4 h5 h6
  rw [Book.size, Book.addressWeight,show range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [map_cons,map_nil,sum_cons,sum_nil]
  omega

theorem ink_bound :
    (book T).shape.ink ≤ (5*(book T).shape.k+59)*(book T).shape.n := by
  change total 7 (book T).ink ≤ _
  have h := total_le (n := 7) (fun l _ => strip_ink T l)
  rw [total_add,total_const] at h
  have ha := address_bound T
  rw [Nat.mul_comm (_+2) 5,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at ha
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem jobs_bound : 2*total 7 (book T).size ≤
    (10*(book T).shape.k+69)*(book T).shape.n+252 := by
  have h := total_le (n := 7) (fun l _ => strip_jobs T l)
  rw [total_mul,total_add,total_const,total_add,total_const,total_mul] at h
  have ha := address_bound T
  rw [Nat.mul_comm (_+2) 5,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at ha
  rw [Nat.add_mul,Nat.mul_assoc]
  omega

theorem signals (k : ℕ) : total 8 (slots k) = 2*k+10 := by
  rw [total,show range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [map_cons,map_nil,sum_cons,sum_nil,slots]
  omega

theorem jobs (B : Book) : total 8 B.shape.jobs = total 7 B.size := by
  rw [total_succ,Shape.jobs,ite_eq_right (by decide),Nat.add_zero]
  apply total_congr
  intro l hl
  rw [Shape.jobs,ite_eq_left hl,Book.shape,memo_eq]

theorem area (B : Book) :
    B.shape.panel = (2*B.shape.k+18)*B.shape.n + total 7 B.size := by
  change total 8 B.shape.width = _
  have he (g : ℕ) : B.shape.width g =
      B.shape.n*slots B.shape.k g + (B.shape.n+B.shape.jobs g) := by
    rw [Shape.width,Shape.guard,Nat.mul_comm]
  rw [total_congr (fun g _ => he g),total_add,total_mul,total_add,total_const,
    signals,jobs,Nat.mul_comm B.shape.n (2*_+10)]
  simp only [Nat.add_mul]
  omega

theorem area_bound :
    (book T).shape.panel+(book T).shape.last ≤ (7*(book T).shape.k+54)*(book T).shape.n+125 := by
  rw [area]
  have h := jobs_bound T
  have hn : (book T).shape.n = (book T).shape.last + 1 := rfl
  simp only [Nat.add_mul,Nat.mul_assoc] at h ⊢
  omega

end UTMs.Binary14.Dense

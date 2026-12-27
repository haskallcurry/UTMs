module

public import UTMs.Binary14.Dense.Space
public import UTMs.Binary14.Dense.Frame

/-!
# Comparing physical lengths

For the same four-position rules, the new program and the packet
queue are each at least sixteen times smaller. This includes the
partial packet. The initial spacer is a separate input parameter.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact

variable {α : Type} (T : Rules α)

theorem sizes :
    (book T).shape.n ≤ T.r ∧ (book T).shape.k ≤ T.k ∧ (book T).shape.d ≤ T.r := by
  have hn : (book T).shape.n ≤ T.r := by
    have := T.u_pos
    have h : (T.size+7)/8 ≤ T.u := Nat.le_pow_clog (by decide) _
    change (T.size-1)+1 ≤ 8*T.u
    omega
  have hk : (book T).shape.k ≤ T.k := Nat.clog_le_of_le_pow (hn.trans_eq T.r_eq)
  exact ⟨hn,hk,(Nat.pow_le_pow_right (by decide) hk).trans_eq T.r_eq.symm⟩

theorem k_min : 3 ≤ T.k := by rw [Rules.k]; omega

theorem width_min : 32 ≤ T.s := by
  have he : 5 ≤ T.exp := Nat.clog_mono_right 2 (show 17 ≤ 2*T.k+11 by
    have := k_min T; omega)
  exact Nat.pow_le_pow_right (n := 2) (by decide) he

theorem area_fits :
    (book T).shape.panel+(book T).shape.last ≤ 4*T.s*T.r := by
  obtain ⟨hn,hk,_⟩ := sizes T
  have hw := width_min T
  have hs := T.fits
  refine le_trans (area_bound T) (le_trans
    (Nat.add_le_add_right (Nat.mul_le_mul (show 7*(book T).shape.k+54 ≤ 7*T.k+54 by omega) hn) 125) ?_)
  by_cases h : T.k ≤ 8
  · have hr : 8 ≤ T.r := by rw [Rules.r]; have := T.u_pos; omega
    have hh := Nat.mul_le_mul_right T.r (show 7*T.k+54+18 ≤ 4*T.s by omega)
    rw [Nat.add_mul] at hh
    omega
  · have hr : 512 ≤ T.r := T.r_eq ▸ Nat.pow_le_pow_right (n := 2) (i := 9) (by decide) (by omega)
    have hh := Nat.mul_le_mul_right T.r (show 7*T.k+54+1 ≤ 4*T.s by omega)
    rw [Nat.add_mul] at hh
    omega

theorem ink_fits : (book T).shape.ink + (book T).shape.d ≤ 5*T.s*T.r := by
  obtain ⟨hn,hk,hd⟩ := sizes T
  have := T.fits
  have := k_min T
  have h := Nat.mul_le_mul (show 5*(book T).shape.k+59 ≤ 5*T.s-1 by omega) hn
  have h₁ := Nat.mul_le_mul_right T.r (show 5*T.s-1+1 ≤ 5*T.s by omega)
  rw [Nat.add_mul] at h₁
  have h₂ := ink_bound T
  omega

theorem exp_bound : (book T).shape.exp ≤ 2+T.rank+T.exp := by
  have he : 2*2^(2+T.rank+T.exp) = T.s*T.r := by
    rw [Nat.pow_add,Nat.pow_add,Rules.s,Rules.r,Rules.u,show (8:ℕ) = 2*2^2 from rfl]
    ac_rfl
  have hd := (sizes T).2.2
  have hw := Nat.mul_le_mul_right T.r (width_min T)
  have ha := area_fits T
  have hi := ink_fits T
  rw [Nat.mul_assoc] at ha hi
  apply Nat.clog_le_of_le_pow
  omega

theorem scale_bound : 4+(frame T).scale ≤ T.scale := by
  rw [scale,Shape.scale,Rules.scale]
  have := exp_bound T
  omega

theorem period_bound : 16*2^(frame T).depth ≤ 2^T.depth := by
  rw [show (16:ℕ) = 2^4 from rfl,← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  rw [Frame.depth,Rules.depth]
  have := scale_bound T
  omega

theorem height_bound : 16*(frame T).h ≤ T.h := by
  have h := Nat.pow_le_pow_right (n := 2) (by decide) (scale_bound T)
  rw [Nat.pow_add,← (frame T).scale_eq,← T.scale_eq,show (2:ℕ)^4 = 16 from rfl] at h
  omega

theorem data_bound (c : Counter.Cfg α) :
    16*((frame T).payload c).length ≤ (T.payload c).length := by
  rw [Frame.payload_length,Rules.payload_length,Nat.mul_add,← Nat.mul_assoc,
    Nat.mul_left_comm 16 c.pos]
  apply Nat.add_le_add
  · apply Nat.mul_le_mul_right
    have := height_bound T
    rw [Frame.cells,Rules.cells]
    omega
  · apply Nat.mul_le_mul_left
    have := height_bound T
    rw [Frame.unitSize,Rules.unitSize]
    omega

theorem program_bound [Nonempty α] :
    16*(pairs (frame T).storeWord).length ≤ (pairs T.storeWord).length := by
  rw [Frame.program_cells,Rules.program_cells,Nat.pow_succ,Nat.pow_succ,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (period_bound T)

end UTMs.Binary14.Dense

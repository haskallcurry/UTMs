module

public import UTMs.Binary13.Blocks

/-!
# Protected positions in a slot

Queries in the first band read a mark or an ordinary block.
The last three quarters of every slot supply ordinary blocks.
The interval between these bands can absorb a change in token count.
-/

@[expose] public section

namespace UTMs.Binary13.Scale

open List

def bank (S : Scale) := 3*(S.w/3)+2

def stamp (S : Scale) (t : ℕ) :=
  decide (t%3 = 2 ∧ S.bank+600 ≤ t ∧ t ≤ S.bank+1110)

def clear (_ : ℕ) := false

def Zone (S : Scale) (t : ℕ) :=
  (S.w ≤ t ∧ t < 2*S.w) ∨ (12*S.w ≤ t ∧ t < S.u)

def Band (S : Scale) (x : List Bool) (k d : ℕ) (f : ℕ → Bool) :=
  ∀ s t, s < k → S.Zone t → Paint x (s*S.u+t-d) (f t)

def panel (S : Scale) (f : ℕ → Bool) (d a : ℕ) :=
  strip (3*S.w-d) (fun i => f (i+d)) ++ copies a short ++ ground (S.u-3*S.w-6*a)

def dFront (S : Scale) := strip (3*S.w) S.stamp ++ copies 1800 Binary13.long ++
  ground (S.u-3*S.w-7*1800)

def dBack (S : Scale) :=
  S.panel S.stamp 1800 1800 ++ copies 112 (S.panel S.stamp 0 S.w)

def gBack (S : Scale) :=
  copies 16 (S.panel clear 0 S.w) ++ copies 99 (S.panel clear 0 0)

variable {S : Scale} {f : ℕ → Bool} {t d a : ℕ}

theorem Zone.lower (h : S.Zone t) : S.w ≤ t := by unfold Zone at h; omega
theorem Zone.upper (h : S.Zone t) : t < S.u := by unfold Zone u at *; omega

theorem stamp_off (h : 3*S.w ≤ t) : S.stamp t = false := by
  have := S.wide
  unfold stamp bank; apply decide_eq_false; omega

theorem panel_shape (f : ℕ → Bool) (hd : d ≤ S.w) (ha : a ≤ S.w) :
    Shape (S.panel f d a) (S.u-d) (S.u-d+a) := by
  apply (((strip_shape _ _).append (short_shape.many _)).append (ground_shape _)).cast
  all_goals unfold u; omega

theorem panel_band (hf : ∀ t, 3*S.w ≤ t → f t = false) (hd : d ≤ S.w) (ha : a ≤ S.w) :
    S.Band (S.panel f d a) 1 d f := by
  intro s t hs ht
  have he : s = 0 := by omega
  rw [he,Nat.zero_mul,Nat.zero_add,panel]
  rcases ht with ⟨hl,hh⟩ | ⟨hl,hh⟩
  · have h := strip_paint (fun i => f (i+d)) (show t-d < 3*S.w-d by omega)
    rw [Nat.sub_add_cancel (by omega : d ≤ t)] at h
    exact (h.left _).left _
  · rw [hf t (by omega)]
    have hi : t-3*S.w-6*a < S.u-3*S.w-6*a := by omega
    exact ((ground_paint hi).right ((strip_shape _ _).append (short_shape.many _))).cast
      (by omega)

theorem dFront_shape (S : Scale) : Shape S.dFront (S.u+1800) S.u := by
  have := S.wide
  apply (((strip_shape _ _).append (long_shape.many _)).append (ground_shape _)).cast
  all_goals unfold u; omega

theorem dFront_band (S : Scale) : S.Band S.dFront 1 0 S.stamp := by
  intro s t hs ht
  have he : s = 0 := by omega
  rw [he,Nat.zero_mul,Nat.zero_add,Nat.sub_zero,dFront]
  rcases ht with ⟨hl,hh⟩ | ⟨hl,hh⟩
  · exact ((strip_paint S.stamp (by omega : t < 3*S.w)).left _).left _
  · have := S.wide
    rw [stamp_off (by omega)]
    have hi : t-3*S.w-8*1800 < S.u-3*S.w-7*1800 := by omega
    exact ((ground_paint hi).right ((strip_shape _ _).append (long_shape.many _))).cast
      (by omega)

theorem gFront_band (S : Scale) : S.Band (ground S.u) 1 0 clear := by
  intro s t hs ht
  rw [show s = 0 by omega,Nat.zero_mul,Nat.zero_add,Nat.sub_zero]
  exact ground_paint ht.upper

namespace Band

variable {x y : List Bool} {k l m : ℕ}

theorem append (h : S.Band x k d f) (g : S.Band y l 0 f) (hx : Shape x (k*S.u-d) m)
    (hd : d ≤ k*S.u) : S.Band (x ++ y) (k+l) d f := by
  intro s t hs ht
  by_cases hk : s < k
  · exact (h s t hk ht).left _
  · have hp := g (s-k) t (by omega) ht
    apply (hp.right hx).cast
    rw [Nat.sub_mul]
    have := slot_le (U := S.u) (show k ≤ s by omega)
    omega

theorem many (h : S.Band x 1 0 f) (hx : Shape x S.u m) (k : ℕ) :
    S.Band (copies k x) k 0 f := by
  induction k with
  | zero => intro s _ hs; omega
  | succ k ih =>
    rw [copies_succ']
    exact ih.append h (by simpa using hx.many k) (by omega)

end Band

theorem dBack_shape (S : Scale) :
    Shape S.dBack (113*S.u-1800) (114*S.u+64*S.w) := by
  have hw : 1800 ≤ S.w := by have := S.wide; omega
  apply ((panel_shape S.stamp hw hw).append
    ((panel_shape (S := S) (d := 0) S.stamp (by omega) le_rfl).many 112)).cast
  all_goals unfold u; omega

theorem dBack_band (S : Scale) : S.Band S.dBack 113 1800 S.stamp := by
  have hw : 1800 ≤ S.w := by have := S.wide; omega
  have hf : ∀ t, 3*S.w ≤ t → S.stamp t = false := fun _ h => stamp_off h
  have hl := panel_shape S.stamp hw hw
  have hr := panel_shape (S := S) (d := 0) S.stamp (by omega) le_rfl
  rw [Nat.sub_zero] at hr
  refine (panel_band hf hw hw).append ((panel_band hf (by omega) le_rfl).many hr 112)
    (m := S.u-1800+1800) ?_ ?_
  · simpa only [one_mul] using hl
  · unfold u; omega

theorem gBack_shape (S : Scale) :
    Shape S.gBack (115*S.u) (114*S.u+64*S.w) := by
  apply (((panel_shape (S := S) (d := 0) clear (by omega) le_rfl).many 16).append
    ((panel_shape (S := S) (d := 0) (a := 0) clear (by omega) (by omega)).many 99)).cast
  all_goals unfold u; omega

theorem gBack_band (S : Scale) : S.Band S.gBack 115 0 clear := by
  have hf : ∀ t, 3*S.w ≤ t → clear t = false := fun _ _ => rfl
  have hl := panel_shape (S := S) (d := 0) clear (by omega) le_rfl
  have hr := panel_shape (S := S) (d := 0) (a := 0) clear (by omega) (by omega)
  rw [Nat.sub_zero] at hl hr
  exact ((panel_band hf (by omega) le_rfl).many hl 16).append
    ((panel_band hf (by omega) (by omega)).many hr 99) (hl.many 16) (by omega)

end UTMs.Binary13.Scale

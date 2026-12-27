module

public import UTMs.Binary13.Repeat

/-!
# The two reading positions of an ordinary packet

The second half of a period reads one of two copies of the lookup
table. The address and the incoming displacement together select a
block. The outgoing displacement determines where the suffix ends.
-/

@[expose] public section

namespace UTMs.Binary13.Address

variable {S : Scale} {A E : Type} (K : Address S A E) (f : Rule A E)
  (x : Face A) (b : Bool) (e i o : Option E)

def offset := S.half b*S.u + K.fine e

theorem origin :
    14*K.offset b e = (if b then S.r*S.U else 0)+14*K.fine e := by
  unfold offset Scale.half Scale.U
  cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> ring

theorem half_le (S : Scale) (b : Bool) : S.half b ≤ S.r := by
  unfold Scale.half; split <;> omega

theorem size : 14*K.offset b e + 3 < S.L := by
  have hh := slot_le (U := S.u) (half_le S b)
  have he : S.u ≤ S.r*S.u := by simpa using Nat.mul_le_mul_right S.u S.pos
  have hw : 4*K.fine e ≤ S.w := K.fine_top _
  have := S.wide
  unfold offset Scale.L Scale.U
  rw [mul_left_comm (2*S.r) 14, mul_assoc]
  have := show S.u = 48*S.w from rfl
  omega

theorem length_post : K.finish (.normal x i o) + (K.base x+K.fine i) =
    114*S.u + K.fine o := by
  have hn : K.shrink x i o ≤ 114*S.u+64*S.w := by
    have := K.shrink_le x i o
    unfold Scale.u; linarith
  have he : K.finish (.normal x i o) + K.shrink x i o = 114*S.u+64*S.w :=
    Nat.sub_add_cancel hn
  have ht := K.shift x i o
  omega

theorem balance (e' : Option E) (h : K.fine e+K.fine o = K.fine e'+K.fine i) :
    14*K.offset b e + (raw (K.packet f (.normal x i o))).length =
      S.L+14*K.offset b e' := by
  rw [(K.shape f _).bits]
  have ht := K.length_post x i o
  have := scale_eq S
  simp only [start,offset,Scale.L,Scale.U]
  rw [mul_left_comm (2*S.r) 14]
  omega

theorem at_slot {s t : ℕ} (h₁ : S.half b < s) (h₂ : s-S.half b ≤ S.interior)
    (h₃ : K.delta x e ≤ t) (h₄ : t < S.u) :
    Paint (K.packet f (.normal x i o)) (s*S.u+t-K.offset b e)
      (K.mark f (s-S.half b) (t-K.delta x e)) := by
  apply (K.inside f _ (by omega : 1 ≤ s-S.half b) h₂ (by omega : t-K.delta x e < S.u)).cast
  have hu := slot_le (U := S.u) h₁
  rw [Nat.succ_mul] at hu
  rw [start,offset,Nat.sub_mul,Nat.sub_mul,Nat.one_mul]
  unfold delta at *
  omega

theorem at_query (q : Query S) :
    Paint (K.packet f (.normal x i o)) (q.slot*S.u+q.pos K-K.offset b e)
      (q.base K ^^ q.out K (f x b e)) := by
  have := q.late
  have := q.early
  have := half_le S b
  have := q.lower K
  have : 4*K.delta x e ≤ S.w := K.hi x e
  rw [← K.normal f q x b e]
  exact K.at_slot f x b e i o (by omega) (by omega) (by omega) (q.zone K).upper

theorem at_clear {s t : ℕ} (h₁ : S.r < s) (h₂ : s ≤ S.interior)
    (h₃ : 12*S.w ≤ t) (h₄ : t < S.u) :
    Paint (K.packet f (.normal x i o)) (s*S.u+t-K.offset b e) false := by
  have := half_le S b
  have : 4*K.delta x e ≤ S.w := K.hi x e
  have hi := K.at_slot f x b e i o (s := s) (t := t) (by omega) (by omega) (by omega) h₄
  rwa [K.clear f _ (by omega)] at hi

theorem fence_far (e' : Option E) (h : K.fine e+K.fine o = K.fine e'+K.fine i) :
    Paint (K.packet f (.normal x i o)) (2*S.r*S.u-K.offset false e-1) false := by
  have h₁ := K.shrink_le x i o
  have h₂ := K.hi x e
  have h₃ := K.shift x i o
  have h₄ : S.u = 48*S.w := rfl
  have := S.wide
  let j := 114*S.u-K.base x-K.fine e-1
  have hl : 6*K.shrink x i o ≤ j := by unfold j; omega
  have hu : j < K.finish (.normal x i o) := by
    have ht := K.length_post x i o
    unfold j; omega
  apply ((K.post_clean x i o j hl hu).right
    ((K.pre_shape _).append (K.body_shape f))).cast
  have := scale_eq S
  unfold j
  simp only [start,offset,Scale.half,Bool.false_eq_true,↓reduceIte,Nat.zero_mul]
  omega

theorem fence_near :
    Paint (K.packet f (.normal x i o)) (2*S.r*S.u-K.offset true e-1) false := by
  have hu : S.u = 48*S.w := rfl
  have : 4*K.delta x e ≤ S.w := K.hi x e
  have := S.wide
  have := S.large
  have hs : S.r-1 ≤ S.interior := by unfold Scale.interior; omega
  have hp := K.inside f (.normal x i o) (s := S.r-1) (t := S.u-K.delta x e-1)
    (by omega) hs (by omega)
  rw [K.clear f _ (by omega)] at hp
  apply hp.cast
  have : S.u+S.u ≤ S.r*S.u := by
    simpa only [two_mul] using Nat.mul_le_mul_right S.u (show 2 ≤ S.r by omega)
  rw [start,offset,Scale.half,ite_eq_left rfl,Nat.sub_mul,Nat.sub_mul,Nat.one_mul,
    Nat.mul_assoc]
  unfold delta at *
  omega

theorem fence (e' : Option E) (h : K.fine e+K.fine o = K.fine e'+K.fine i) :
    phase (raw (K.packet f (.normal x i o))) (S.L-(14*K.offset b e+3)) = true := by
  have hp : Paint (K.packet f (.normal x i o)) (2*S.r*S.u-K.offset b e-1) false := by
    cases b
    · exact K.fence_far f x e i o e' h
    · exact K.fence_near f x e i o
  have hl := K.size b e
  have he : S.L = 14*(2*S.r*S.u) := by unfold Scale.L Scale.U; ring
  rw [show S.L-(14*K.offset b e+3) = 14*(2*S.r*S.u-K.offset b e-1+1)-3 by omega]
  exact hp.fence

theorem single {p : Probes S.m S.L}
    (e' : Option E) (h : K.fine e+K.fine o = K.fine e'+K.fine i)
    (hc : ∀ j, j+1 < S.m → ∃ t, p.cut j = 14*K.offset b e+3+t ∧
      (!phase (raw (K.packet f (.normal x i o))) t) =
        signature (K.packet f (f x b e)) (j+1)) :
    (p.period S.tokens S.d S.cost).Flow (14*K.offset b e)
      (raw (K.packet f (.normal x i o))) (14*K.offset b e') (raw (K.packet f (f x b e))) := by
  intro a ha
  let z := raw (K.packet f (.normal x i o))
  let j := S.L-(14*K.offset b e+3)
  have hl := K.size b e
  have hs := K.balance f x b e i o e' h
  have hz : z.length = j+(14*K.offset b e'+3) := by unfold z j; omega
  have ht := lag_of_drop hz (K.fence f x b e i o e' h) (K.even f _)
  have he : a ++ z = (a ++ z.take j) ++ z.drop j := by rw [List.append_assoc,List.take_append_drop]
  refine ⟨_,_,he,ht,Reads.feeds (P := p.period S.tokens S.d S.cost)
    (p.window S.tokens he ha ht hs (K.even f _) (K.length f _) (K.even f _) ?_)⟩
  intro i hi
  obtain ⟨u,hu,hv⟩ := hc i hi
  rw [phase_lag ha z hu]
  exact hv

end UTMs.Binary13.Address

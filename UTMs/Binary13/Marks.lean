module

public import UTMs.Binary13.Query

/-!
# Storing a finite lookup table

The interior is common to all packets. Each control token samples
a different slot. Within that slot, letters and small displacements
give different block indices. A second copy serves the half-period
displacement. Two further sets of marks control growth and shutdown.
-/

@[expose] public section

namespace UTMs.Binary13

def Scale.half (S : Scale) (b : Bool) := if b then S.r else 0

namespace Address

variable {S : Scale} {A E : Type} (K : Address S A E) (f : Rule A E)

def delta (x : Face A) (e : Option E) := K.base x + K.fine e

def special (s t : ℕ) :=
  ∃ q : Query S, s = q.slot+1 ∧ t = q.pos K ∧ q.flip K = true

def lookup (s t : ℕ) :=
  ∃ (q : Query S) (x : Face A) (b : Bool) (e : Option E),
    s+S.half b = q.slot ∧ t+K.delta x e = q.pos K ∧
    (q.base K ^^ q.out K (f x b e)) = true

open scoped Classical in
noncomputable def mark (s t : ℕ) :=
  decide (S.stamp (t+1800) = true ∨ K.special s t ∨ K.lookup f s t)

variable {s t : ℕ}

theorem marked :
    K.mark f s t = true ↔ S.stamp (t+1800) = true ∨ K.special s t ∨ K.lookup f s t := by
  simp [mark]

theorem lookup_bounds (h : K.lookup f s t) : t+1800 < S.w ∧ t%3 = 2 := by
  obtain ⟨q,x,b,e,_,he,_⟩ := h
  have := q.upper K
  have := q.align K
  have := K.lo x
  have := K.align x e
  unfold delta at *
  omega

theorem special_bounds (h : K.special s t) : S.w ≤ t ∧ t ≤ S.w+1110 ∧ t%3 = 2 := by
  obtain ⟨q,_,rfl,_⟩ := h
  exact ⟨q.lower K,q.upper K,q.align K⟩

theorem stamp_bounds (h : S.stamp (t+1800) = true) :
    S.w ≤ t+1800 ∧ t < S.w ∧ t%3 = 2 := by
  unfold Scale.stamp Scale.bank at h
  have := of_decide_eq_true h
  omega

theorem mark_bounds (h : K.mark f s t = true) : t < 3*S.w ∧ t%3 = 2 := by
  have := S.wide
  rcases (K.marked f).mp h with h | h | h
  · have := stamp_bounds h; omega
  · have := K.special_bounds h; omega
  · have := K.lookup_bounds f h; omega

theorem clear (s : ℕ) (ht : 3*S.w ≤ t) : K.mark f s t = false := by
  cases h : K.mark f s t
  · rfl
  · have := K.mark_bounds f h; omega

theorem drain (s : ℕ) (q : Query S) :
    K.mark f s (q.pos K-1800) = q.down K := by
  have := q.lower K
  have := q.upper K
  have := S.wide
  rw [Bool.eq_iff_iff,K.marked,Nat.sub_add_cancel (by omega : 1800 ≤ q.pos K),q.stamp]
  refine ⟨?_,fun h => .inl h⟩
  rintro (h|h|h)
  · exact h
  · have := K.special_bounds h; omega
  · have := K.lookup_bounds f h; omega

theorem grow (s : ℕ) (q : Query S) :
    K.mark f s (q.pos K) = (if s = q.slot+1 then q.flip K else false) := by
  have := q.lower K
  rw [Bool.eq_iff_iff,K.marked]
  constructor
  · rintro (h|h|h)
    · have := stamp_bounds h; omega
    · obtain ⟨p,hs,hp,hf⟩ := h
      have := p.singleton K q hf hp.symm
      subst p
      rwa [ite_eq_left hs]
    · have := K.lookup_bounds f h; omega
  · split
    · exact fun h => .inr (.inl ⟨q,by assumption,rfl,h⟩)
    · intro h; contradiction

theorem normal (q : Query S) (x : Face A) (b : Bool) (e : Option E) :
    K.mark f (q.slot-S.half b) (q.pos K-K.delta x e) =
      (q.base K ^^ q.out K (f x b e)) := by
  have := q.lower K
  have := q.upper K
  have := q.late
  have := S.wide
  have := S.pos
  have h₁ : 3600 ≤ K.delta x e := by unfold delta; have := K.lo x; omega
  have h₂ : 4*K.delta x e ≤ S.w := K.hi x e
  have h₃ : S.half b ≤ q.slot := by unfold Scale.half; split <;> omega
  have ht := Nat.sub_add_cancel (by omega : K.delta x e ≤ q.pos K)
  rw [Bool.eq_iff_iff,K.marked]
  constructor
  · rintro (h|h|h)
    · have := stamp_bounds h; omega
    · have := K.special_bounds h; omega
    · obtain ⟨p,y,c,g,hs,hp,hf⟩ := h
      have hb : b = c := by
        have := p.late
        have := p.early
        have := q.early
        unfold Scale.interior at *
        cases b <;> cases c <;> simp only [Scale.half, Bool.false_eq_true,↓reduceIte] at hs h₃ ⊢
        all_goals omega
      subst c
      rw [Nat.sub_add_cancel h₃] at hs
      have := q.injective p hs
      subst p
      obtain ⟨rfl,rfl⟩ := K.unique x e y g (Nat.add_left_cancel (ht.trans hp.symm))
      exact hf
  · intro h
    exact .inr (.inr ⟨q,x,b,e,Nat.sub_add_cancel h₃,ht,h⟩)

end Address

end UTMs.Binary13

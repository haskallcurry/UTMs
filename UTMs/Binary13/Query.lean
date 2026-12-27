module

public import UTMs.Binary13.Frame

/-!
# Control probes

Each token of the two outer fields gets one slot to itself.
When an extra packet is required, only two short intervals of
tokens need to change. Their probes have distinct positions
within a slot, so a wrap can address them individually.
-/

@[expose] public section

namespace UTMs.Binary13

structure Query (S : Scale) where
  side : Bool
  j : ℕ
  bound : j < if side then S.back else S.front

namespace Scale

def last (S : Scale) := 2*S.r-118-S.back
def pump (S : Scale) := S.r+5+S.front

theorem room (S : Scale) : S.pump*9+8*S.r+9 ≤ S.last*9 := by
  have := S.long
  have := S.wide
  unfold pump last back front u
  omega

theorem space (S : Scale) : S.pump < S.last := by have := S.room; omega

theorem last_end (S : Scale) : S.last + S.back + 118 = 2*S.r := by
  have h := S.space
  unfold last at *
  omega

end Scale

namespace Query

variable {S : Scale} {A E : Type}

def slot (q : Query S) := (if q.side then S.last else S.r+3)+q.j

theorem late (q : Query S) : S.r+3 ≤ q.slot := by
  have := S.space
  unfold Scale.pump at *
  unfold slot
  split <;> omega

theorem early (q : Query S) : q.slot+1 ≤ S.interior := by
  have hb := q.bound
  have hh := S.last_end
  have := S.space
  unfold Scale.pump at *
  unfold slot Scale.interior
  split <;> split at hb <;> omega

theorem injective (q q' : Query S) (h : q.slot = q'.slot) : q = q' := by
  rcases q with ⟨s,j,hj⟩
  rcases q' with ⟨t,i,hi⟩
  have := S.space
  unfold Scale.pump at *
  have h₁ := hj
  have h₂ := hi
  cases s <;> cases t <;> simp only [slot, Bool.false_eq_true,↓reduceIte] at *
  all_goals congr <;> omega

variable (K : Address S A E)

def out (q : Query S) (x : Cell A E) := K.bit q.side q.j x
def base (q : Query S) := q.out K (plain .blank)
def flip (q : Query S) := q.base K ^^ q.out K (plain .pad)
def down (q : Query S) := q.base K ^^ q.out K .drain

def tag (q : Query S) :=
  if q.flip K then (if q.side then 85 else 1) + q.j%84 else 0

def pos (q : Query S) := S.bank+3*q.tag K+if q.down K then 600 else 0

theorem lower (q : Query S) : S.w ≤ q.pos K := by unfold pos Scale.bank; omega

theorem max_tag (q : Query S) : q.tag K ≤ 168 := by unfold tag; split_ifs <;> omega

theorem upper (q : Query S) : q.pos K ≤ S.w+1110 := by
  have := q.max_tag K
  unfold pos Scale.bank
  split <;> omega

theorem align (q : Query S) : q.pos K % 3 = 2 := by
  unfold pos Scale.bank
  split <;> omega

theorem zone (q : Query S) : S.Zone (q.pos K) :=
  .inl ⟨q.lower K,by have := q.upper K; have := S.wide; omega⟩

theorem stamp (q : Query S) : S.stamp (q.pos K) = q.down K := by
  have := q.max_tag K
  rw [Scale.stamp,q.align]
  unfold pos
  cases h : q.down K
  · apply decide_eq_false; simp only [Bool.false_eq_true,↓reduceIte]; omega
  · apply decide_eq_true; simp only [↓reduceIte]; exact ⟨trivial,by omega,by omega⟩

theorem qspace (S : Scale) : 7*((64*S.w+3600)+3) ≤ 114*S.u+64*S.w := by
  have := S.wide
  unfold Scale.u; linarith

theorem interval (q : Query S) (h : q.flip K = true) :
    let a := if q.side then 64*S.w+3600 else 3600
    28*a ≤ q.j ∧ q.j < 28*a+84 := by
  have hn : q.base K ≠ q.out K (plain .pad) := by
    intro he
    rw [flip,he,Bool.xor_self] at h
    contradiction
  have := S.wide
  simp only [base,out,Address.bit,plain] at hn
  cases hs : q.side
  · simp only [hs,Bool.false_eq_true,↓reduceIte,Address.pre,K.blank,K.pad] at hn
    exact field_change (a := 3600) long_shape (by unfold Scale.u; omega) hn
  · simp only [hs,↓reduceIte,Address.post,Address.shrink,K.blank,K.pad,K.neutral,
      Nat.add_zero,Nat.sub_zero] at hn
    exact field_change short_shape (qspace S) hn

theorem singleton (q q' : Query S) (hf : q.flip K = true) (hp : q.pos K = q'.pos K) : q = q' := by
  have hm := q.max_tag K
  have hn := q'.max_tag K
  have ht : q.tag K = q'.tag K := by
    unfold pos at hp
    split_ifs at hp <;> omega
  rw [tag,tag,hf] at ht
  simp only [↓reduceIte] at ht
  cases hg : q'.flip K
  · simp only [hg,Bool.false_eq_true,↓reduceIte] at ht
    split_ifs at ht <;> omega
  · simp only [hg,↓reduceIte] at ht
    have hu := q.interval K hf
    have hv := q'.interval K hg
    apply injective
    unfold slot
    split_ifs at * <;> omega

end Query

end UTMs.Binary13

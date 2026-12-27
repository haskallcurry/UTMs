module

public import UTMs.Binary13.Pump

/-!
# Interleaving the control and interior probes

The two control fields are sampled at most once in each slot.
Between them the probes for the shared interior are packed twelve
to a block. All probes are in the second half of a period.
-/

@[expose] public section

namespace UTMs.Binary13

inductive Site (S : Scale)
  | field (q : Query S)
  | mid (j : ℕ) (h : j < S.middle)

namespace Site

variable {S : Scale} {A E : Type}

def idx : Site S → ℕ
  | .field q => (if q.side then S.front+S.middle else 0)+q.j
  | .mid j _ => S.front+j

def slot : Site S → ℕ
  | .field q => q.slot
  | .mid j _ => S.col (j/12)

def select (S : Scale) (i : ℕ) : Site S :=
  if h : i < S.front then .field ⟨false,i,h⟩
  else if g : i-S.front < S.middle then .mid (i-S.front) g
  else if l : i-S.front-S.middle < S.back then .field ⟨true,i-S.front-S.middle,l⟩
  else .field ⟨false,0,by change 0 < 4*S.u; unfold Scale.u; have := S.wide; omega⟩

theorem selected {i : ℕ} (hi : i < S.m) : (select S i).idx = i := by
  rw [S.split_m] at hi
  unfold select; split_ifs <;> simp only [idx,Bool.false_eq_true,↓reduceIte] <;> omega

theorem bounds (s : Site S) : S.r < s.slot ∧ s.slot ≤ S.interior := by
  cases s with
  | field q => have := q.late; have := q.early; simp only [slot]; omega
  | mid j h =>
    have := S.col_bound h
    have := S.last_end
    unfold Scale.pump at *
    simp only [slot,Scale.interior]; omega

variable (K : Address S A E) (f : Rule A E)

def block : Site S → ℕ
  | .field q => q.pos K
  | .mid j _ => S.sub (j/12)

noncomputable def bit : Site S → ℕ
  | .field q => if q.base K then 1 else 3
  | .mid j _ => K.tap f j

noncomputable def within (s : Site S) := 14*s.block K + s.bit K f

noncomputable def cut (s : Site S) := 3+s.slot*S.U+s.within K f

theorem block_bounds (s : Site S) : S.w ≤ s.block K ∧ s.block K < S.u := by
  cases s with
  | field q => exact ⟨q.lower K,(q.zone K).upper⟩
  | mid j h =>
    have := S.sub_bound (j/12)
    simp only [block]; omega

theorem bit_bound (s : Site S) : s.bit K f < 14 := by
  cases s with
  | field q => simp only [bit]; split <;> decide
  | mid j h => exact K.tap_lt f _

theorem low (s : Site S) : s.within K f < S.U := by
  have := s.bit_bound K f
  have := s.block_bounds K
  unfold within Scale.U
  omega

theorem end_bound (s : Site S) : s.cut K f < S.L := by
  have := s.low K f
  have hb := s.bounds
  have := S.wideU
  have hh : s.slot+2 ≤ 2*S.r := by unfold Scale.interior at *; omega
  have he := Nat.mul_le_mul_right S.U hh
  rw [Nat.add_mul] at he
  unfold cut Scale.L
  omega

theorem earlier {s t : Site S} (h : s.slot < t.slot) : s.cut K f < t.cut K f := by
  have := slot_lt (j := t.within K f) h (s.low K f)
  unfold cut
  omega

theorem number (s : Site S) :
    s.cut K f = 3+14*(s.slot*S.u+s.block K)+s.bit K f := by
  unfold cut within Scale.U; ring

theorem mid_order {i j : ℕ} (hi : i < S.middle) (hj : j < S.middle) (h : i < j) :
    (mid i hi).cut K f < (mid j hj).cut K f := by
  rw [number,number]
  have hl := K.tap_lt f i
  simp only [slot,block,bit]
  by_cases he : i/12 = j/12
  · have hs : i%12 < j%12 := by omega
    unfold Address.tap
    rw [he]
    have := skip_mono (K.ink f (3*(j/12)+2)) hs
    omega
  · have := S.col_mono (show i/12 < j/12 by omega)
    omega

theorem ordered (s t : Site S) (h : s.idx < t.idx) : s.cut K f < t.cut K f := by
  have := S.space
  unfold Scale.pump at *
  cases s with
  | field q =>
    have hq := q.bound
    cases t with
    | field p =>
      have hp := p.bound
      apply earlier
      simp only [idx] at h
      simp only [slot,Query.slot]
      split_ifs at * <;> omega
    | mid j hj =>
      apply earlier
      have := (S.col_bound hj).1
      unfold Scale.pump at *
      simp only [idx] at h
      simp only [slot,Query.slot]
      split_ifs at * <;> omega
  | mid i hi =>
    cases t with
    | field q =>
      have hq := q.bound
      apply earlier
      have := (S.col_bound hi).2
      simp only [idx] at h
      simp only [slot,Query.slot]
      split_ifs at * <;> omega
    | mid j hj =>
      apply mid_order
      simp only [idx] at h
      omega

noncomputable def probes : Probes S.m S.L where
  cut i := (select S i).cut K f
  pos := by intro i hi; unfold cut; omega
  bound := fun _ _ => end_bound K f _
  ordered := by
    intro i j hi hj
    apply ordered
    rw [selected (by omega),selected hj]
    exact hi

end Site

end UTMs.Binary13

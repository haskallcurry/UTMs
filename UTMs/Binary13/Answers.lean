module

public import UTMs.Binary13.Sites

/-!
# Answers at all probes

A field token needs one mark exactly when its answer differs from
the blank packet's. An interior token always reads a clean block.
-/

@[expose] public section

namespace UTMs.Binary13.Site

variable {S : Scale} {A E : Type} (K : Address S A E) (f : Rule A E)

def change (z : Cell A E) : Site S → Bool
  | .field q => q.base K ^^ q.out K z
  | .mid _ _ => false

theorem hit (s : Site S) (z : Cell A E) {x : List Bool} {i : ℕ}
    (h : Paint x i (s.change K z)) :
    (!phase (raw x) (14*i+s.bit K f)) = signature (K.packet f z) (s.idx+1) := by
  cases s with
  | mid j hj =>
    simp only [change] at h
    simp only [bit,idx]
    rw [h.sample (K.tap_lt f _).le,K.tap_sig f hj,K.sig_body f z hj]
  | field q =>
    simp only [change] at h
    simp only [bit,idx]
    rw [h.probe,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
    have hb := q.bound
    unfold Query.out
    cases hs : q.side
    · simp only [hs,Bool.false_eq_true,↓reduceIte,Nat.zero_add] at hb ⊢
      exact (K.sig_pre f z hb).symm
    · exact (K.sig_post f z q.j).symm

theorem normal (s : Site S) (x : Face A) (b : Bool) (e i o : Option E) :
    Paint (K.packet f (.normal x i o)) (s.slot*S.u+s.block K-K.offset b e)
      (s.change K (f x b e)) := by
  have hh := s.bounds
  cases s with
  | field q => exact K.at_query f x b e i o q
  | mid j hj =>
    exact K.at_clear f x b e i o hh.1 hh.2 (S.sub_bound _).1 (S.sub_bound _).2

theorem drain (s : Site S) (a : ℕ) (ha : a < 2*S.r-1) :
    Paint (K.packet f .drain) (a*S.u+s.block K) (s.change K .drain) := by
  cases s with
  | field q => exact K.d_query f q ha
  | mid j hj => exact K.d_clean f ha (S.sub_bound _).1 (S.sub_bound _).2

def released (S : Scale) (k : ℕ) : Cell A E :=
  if k = 2*S.r then plain .pad else plain .blank

theorem grow (s : Site S) (k : ℕ) (hk : k < 2*S.r+1) :
    Paint (K.packet f .grow) (wrap (2*S.r+1) k s.slot * S.u+s.block K)
      (s.change K (released S k)) := by
  have hs : s.slot < 2*S.r+1 := by
    have := s.bounds
    unfold Scale.interior at *
    omega
  have ha := wrap_lt hk hs
  cases s with
  | mid j hj => exact K.g_clean f ha (S.sub_bound _).1 (S.sub_bound _).2
  | field q =>
    have h := K.g_query f q ha
    change Paint _ _ (if wrap (2*S.r+1) k q.slot = q.slot+1 then q.flip K else false) at h
    have hh : q.slot+1 < 2*S.r := by
      have := q.early
      unfold Scale.interior at *
      omega
    by_cases he : k = 2*S.r
    · rw [ite_eq_left (by unfold wrap; split <;> omega)] at h
      rw [released,ite_eq_left he]
      exact h
    · rw [ite_eq_right (by unfold wrap; split <;> omega)] at h
      simp only [released,he,↓reduceIte,change,Query.base,Bool.xor_self]
      exact h

theorem ordinary (x : Face A) (b : Bool) (e i o : Option E) (j : ℕ) (hj : j+1 < S.m) :
    ∃ t, (probes K f).cut j = 14*K.offset b e+3+t ∧
      (!phase (raw (K.packet f (.normal x i o))) t) =
        signature (K.packet f (f x b e)) (j+1) := by
  let s := select S j
  have h := s.hit K f _ (s.normal K f x b e i o)
  have he : s.idx = j := selected (by omega)
  rw [he] at h
  refine ⟨_,?_,h⟩
  change s.cut K f = _
  rw [number]
  have hi := slot_le (U := S.u) ((Address.half_le S b).trans s.bounds.1.le)
  have := s.block_bounds K
  have := K.fine_top e
  unfold Address.offset
  omega

end UTMs.Binary13.Site

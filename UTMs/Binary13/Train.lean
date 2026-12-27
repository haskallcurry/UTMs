module

public import UTMs.Binary13.Match

/-!
# Creating space

A row of r identical packets gains half a period. A second such
row gains another half and yields an extra packet at its right end.
-/

@[expose] public section

namespace UTMs.Binary13

open List

structure Train (P : Period) (r U : ℕ) (x b c : List Bool) : Prop where
  pos : 0 < r
  advance : ∀ k a, k < 2*r → Aligned U (2*r+1) r k x a →
    ∃ v a', a ++ x = v ++ a' ∧ Aligned U (2*r+1) r (k+1) x a' ∧ P.Feeds v b
  extra : ∀ a, Aligned U (2*r+1) r (2*r) x a →
    ∃ v a', a = v ++ a' ∧ Lag 0 a' ∧ P.Feeds v c

namespace Train

variable {P : Period} {r U : ℕ} {a x b c : List Bool}

theorem make {m d : ℕ} {p : Probes m (2*r*U)} (hm : 0 < m) (hd : 2*r*U+m = 2^d)
    (hr : 0 < r) (R : Reel U (2*r+1) x)
    (h : ∀ k, k < 2*r → Match p U (2*r+1) r k x b)
    (hc : Match p U (2*r+1) r (2*r) x c) :
    Train (p.period hm d hd) r U x (raw b) (raw c) := by
  refine ⟨hr,?_,?_⟩
  · intro k a hk ha
    obtain ⟨v,he,hv⟩ := suffix_step R (show k+1 < 2*r+1 by omega) ha.lag
    have hl := R.lag (show k+1 < 2*r+1 by omega)
    rw [Nat.add_sub_cancel] at hv
    refine ⟨v,_,he,⟨hl,fun _ => rfl⟩,?_⟩
    exact Reads.feeds (P := p.period hm d hd)
      ((h k hk).single hm R (by omega) ha hv hl.2 he)
  · intro a ha
    obtain ⟨v,he,hv⟩ := suffix_wrap R
    rw [← ha.eq (by omega)] at he
    have hl := R.lag (show 0 < 2*r+1 by omega)
    rw [Nat.zero_mul] at hl
    refine ⟨v,_,he,hl,?_⟩
    exact Reads.feeds (P := p.period hm d hd) (hc.single (b := tailAt U (2*r+1) x 0 ++ x) hm R (by omega) ha hv
      (by rw [zeros_append,hl.2,R.even]; rfl) (by rw [he,append_assoc]))

theorem many (t : Train P r U x b c) (k n : ℕ) (hn : 0 < n) (hk : k+n ≤ 2*r)
    (ha : Aligned U (2*r+1) r k x a) :
    ∃ v a', a ++ copies n x = v ++ a' ∧ Aligned U (2*r+1) r (k+n) x a' ∧
      P.Feeds v (copies n b) := by
  induction n generalizing a k with
  | zero => omega
  | succ n ih =>
    obtain ⟨v,u,he,hu,hv⟩ := t.advance k a (by omega) ha
    cases n with
    | zero => rw [copies_one,copies_one]; exact ⟨v,u,he,hu,hv⟩
    | succ n =>
      obtain ⟨w,z,he',hz,hw⟩ := ih (k+1) (by omega) (by omega) hu
      rw [copies_succ,copies_succ _ b,← append_assoc,he,append_assoc,he']
      refine ⟨v ++ w,z,by rw [append_assoc],?_,hv.append hw⟩
      rwa [show k+(n+1+1) = k+1+(n+1) by omega]

theorem half (t : Train P r U x b c) :
    P.Flow 0 (copies r x) (r*U) (copies r b) := by
  intro a ha
  have ha' : Aligned U (2*r+1) r 0 x a := ⟨by rwa [Nat.zero_mul],by intro h; omega⟩
  obtain ⟨v,z,he,hz,hv⟩ := t.many 0 r t.pos (by omega) ha'
  rw [Nat.zero_add] at hz
  exact ⟨v,z,he,hz.lag,hv⟩

theorem second (t : Train P r U x b c) :
    P.Flow (r*U) (copies r x) 0 (copies r b ++ c) := by
  intro a ha
  have ha' : Aligned U (2*r+1) r r x a := ⟨ha,by intro h; omega⟩
  obtain ⟨v,z,he,hz,hv⟩ := t.many r r t.pos (by omega) ha'
  rw [← Nat.two_mul] at hz
  obtain ⟨w,u,he',hu,hw⟩ := t.extra z hz
  exact ⟨v ++ w,u,by rw [he,he',append_assoc],hu,hv.append hw⟩

theorem whole (t : Train P r U x b c) :
    P.Flow 0 (copies (2*r) x) 0 (copies (2*r) b ++ c) := by
  rw [Nat.two_mul,copies_add,copies_add,append_assoc]
  exact t.half.append t.second

end Train

end UTMs.Binary13

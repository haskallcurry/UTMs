module

public import UTMs.Binary13.Match

/-!
# Draining a finite queue

The infinite periodic pattern reproduces itself with one fewer slot
per period. Any surviving finite prefix must therefore get shorter.
We allow a read to use tokens produced during that very period.
-/

@[expose] public section

namespace UTMs.Binary13

open List

structure Drain (P : Period) (N U : ℕ) (x : List Bool) : Prop where
  pos : 0 < N
  reel : Reel U N (raw x)
  advance : ∀ k a, k+1 < N → Aligned U N 0 (k+1) (raw x) a →
    ∃ v, a ++ raw x = v ++ tailAt U N (raw x) k ∧ Reads P.groups v x
  first : ∀ a, Lag 0 a → ∃ v, a ++ raw x ++ raw x = v ++ tailAt U N (raw x) (N-1) ∧
    Reads P.groups v x


namespace Drain

variable {P : Period} {N U : ℕ} {a x : List Bool}

theorem make {m d : ℕ} {p : Probes m ((N+1)*U)} (hm : 0 < m) (hd : (N+1)*U+m = 2^d)
    (hn : 0 < N) (R : Reel U N (raw x)) (h : ∀ k, k < N → Match p U N 0 k (raw x) x) :
    Drain (p.period hm d hd) N U x := by
  refine ⟨hn,R,?_,?_⟩
  · intro k a hk ha
    let i := (N-k)*U-3
    let v := a ++ (raw x).take i
    have he : a ++ raw x = v ++ tailAt U N (raw x) k := by
      unfold v i
      rw [append_assoc,tailAt,take_append_drop]
    have hv : v.length = (N+1)*U := by
      have hh := congrArg List.length he
      rw [length_append,length_append,ha.lag.1,R.len,(R.lag (show k < N by omega)).1,
        Nat.succ_mul] at hh
      rw [Nat.succ_mul]; omega
    exact ⟨v,he,(h _ hk).single hm R hk ha hv (R.lag (by omega)).2 he⟩
  · intro a ha
    let i := (N-(N-1))*U-3
    let v := a ++ raw x ++ (raw x).take i
    have he : a ++ raw x ++ raw x = v ++ tailAt U N (raw x) (N-1) := by
      unfold v i
      rw [append_assoc (a ++ raw x),tailAt,take_append_drop]
    have hl := R.lag (show N-1 < N by omega)
    have hv : v.length = (N+1)*U := by
      have hh := congrArg List.length he
      rw [length_append,length_append,length_append,ha.1,R.len,hl.1,Nat.sub_mul,Nat.one_mul] at hh
      have : U ≤ N*U := by simpa using Nat.mul_le_mul_right U hn
      rw [Nat.succ_mul]; omega
    have ha' : Aligned U N 0 0 (raw x) a := ⟨by rwa [Nat.zero_mul],by intro h'; omega⟩
    exact ⟨v,he,(h _ hn).reads hm R hn ha' hv hl.2 R.even he⟩

theorem finish (h : Drain P N U x) (B k n : ℕ) (hk : k < N)
    (ha : Aligned U N 0 k (raw x) a) (hb : k+N*n < B) :
    P.Stops (a ++ copies n (raw x)) := by
  induction B generalizing k n a with
  | zero => omega
  | succ B ih =>
    intro i g hw
    by_contra hn
    cases k with
    | succ k =>
      obtain ⟨v,he,hv⟩ := h.advance k a hk ha
      have hh := h.reel.lag (show k < N by omega)
      have hs := ih k n (by omega) ⟨hh,fun _ => rfl⟩ (by omega)
      have he' : (a ++ copies n (raw x)) ++ raw x =
          v ++ (tailAt U N (raw x) k ++ copies n (raw x)) := by
        rw [append_assoc,← copies_succ',copies_succ,← append_assoc,he,append_assoc]
      obtain ⟨w,hw',hg,i',g',hn'⟩ :=
        Period.survive hv hw i g hn [] _ (by rw [append_nil]; exact he')
      rw [he'] at hw'
      have := append_cancel_left hw'
      subst w
      exact hn' (hs _ _ hg)
    | zero =>
      have hl := ha.lag
      rw [Nat.zero_mul] at hl
      obtain ⟨v,he,hv⟩ := h.first _ hl
      cases n with
      | zero =>
        rw [copies_zero,append_nil] at hw hn
        obtain ⟨w,hw',_⟩ := Period.survive hv hw i g hn _ _ he
        rw [hw',append_assoc] at he
        have hh := congrArg List.length (append_cancel_left he)
        rw [length_append,h.reel.len,(h.reel.lag (show N-1 < N by omega)).1,
          Nat.sub_mul,Nat.one_mul] at hh
        have hu := h.reel.size
        have hub : U ≤ N*U := by simpa using Nat.mul_le_mul_right U h.pos
        by_cases heq : U = 3
        · have hz := congrArg zeros (append_cancel_left he)
          rw [zeros_append,h.reel.even,(h.reel.lag (by omega)).2] at hz
          have hw0 : w = [] := by apply eq_nil_of_length_eq_zero; omega
          rw [hw0] at hz
          contradiction
        · omega
      | succ n =>
        have hh := h.reel.lag (show N-1 < N by omega)
        rw [Nat.mul_succ] at hb
        have hs := ih (N-1) n (by omega) ⟨hh,fun _ => rfl⟩ (by omega)
        have he' : (a ++ copies (n+1) (raw x)) ++ raw x =
            v ++ (tailAt U N (raw x) (N-1) ++ copies n (raw x)) := by
          rw [append_assoc,← copies_succ',copies_succ,copies_succ,← append_assoc,
            ← append_assoc,he,append_assoc]
        obtain ⟨w,hw',hg,i',g',hn'⟩ :=
          Period.survive hv hw i g hn [] _ (by rw [append_nil]; exact he')
        rw [he'] at hw'
        have := append_cancel_left hw'
        subst w
        exact hn' (hs _ _ hg)

theorem stops (h : Drain P N U x) (n : ℕ) : P.Ends 0 (copies n (raw x)) := by
  intro a ha
  exact h.finish (N*n+1) 0 n h.pos ⟨by rwa [Nat.zero_mul],by intro h'; omega⟩ (by omega)

end Drain

end UTMs.Binary13

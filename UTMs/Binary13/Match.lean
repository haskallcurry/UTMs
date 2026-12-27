module

public import UTMs.Binary13.Reel

/-!
# The local equations for a repeated packet

For each token the indicated input position must have the prescribed
prefix parity. Any suffix satisfying the displacement invariant works
until the first probe wraps into that suffix.
-/

@[expose] public section

namespace UTMs.Binary13

open List

structure Match {m L : ℕ} (p : Probes m L) (U N r k : ℕ) (x y : List Bool) : Prop where
  len : y.length = m
  even : zeros (raw y) = false
  read : ∀ i, i+1 < m → ∃ s j, r ≤ s ∧ s < N ∧ j < U ∧ p.cut i = 3+s*U+j ∧
    (!phase x (wrap N k s * U+j)) = signature y (i+1)

structure Aligned (U N r k : ℕ) (x a : List Bool) : Prop where
  lag : Lag (k*U) a
  eq : r < k → a = tailAt U N x k

namespace Match

variable {m L U N r k : ℕ} {p : Probes m L} {a b x y v z : List Bool}

theorem reads (h : Match p U N r k x y) (hm : 0 < m) (R : Reel U N x) (hk : k < N)
    (ha : Aligned U N r k x a) (hv : v.length = L) (hb : zeros b = true)
    (hz : zeros z = false) (he : a ++ x ++ z = v ++ b) : Reads p.groups v y := by
  have ht := congrArg zeros he
  rw [zeros_append,zeros_append,zeros_append,ha.lag.2,R.even,hz,hb] at ht
  apply p.reads hm v y hv h.len (by rw [h.even]; simpa using ht.symm)
  intro i hi
  obtain ⟨s,j,hs,hn,hj,he',hc⟩ := h.read i hi
  have hvs : p.cut i ≤ v.length := by rw [hv]; exact (p.bound _ (by omega)).le
  have hxs : p.cut i ≤ (a ++ x).length := by
    rw [he',length_append,ha.lag.1,R.len]
    have := slot_lt (j := 0) hn hj
    omega
  rw [← phase_left v b hvs,← he,phase_left _ _ hxs,he',
    R.sample hk ha.lag (fun t => ha.eq (by omega)) hj,hc]

theorem single (h : Match p U N r k x y) (hm : 0 < m) (R : Reel U N x) (hk : k < N)
    (ha : Aligned U N r k x a) (hv : v.length = L) (hb : zeros b = true)
    (he : a ++ x = v ++ b) : Reads p.groups v y :=
  h.reads (z := []) hm R hk ha hv hb rfl (by rw [append_nil,he])

end Match

theorem suffix_step {U N k : ℕ} {a x : List Bool} (R : Reel U N x) (hk : k+1 < N)
    (ha : Lag (k*U) a) :
    ∃ v, a ++ x = v ++ tailAt U N x (k+1) ∧ v.length = (N-1)*U := by
  let i := (N-(k+1))*U-3
  refine ⟨a ++ x.take i,by rw [append_assoc,tailAt,take_append_drop],?_⟩
  have h₂ := slot_strict hk R.size
  have h₃ : i ≤ x.length := by
    rw [R.len]
    exact (Nat.sub_le _ _).trans (slot_le (Nat.sub_le _ _))
  rw [length_append,ha.1,length_take,min_eq_left h₃,Nat.sub_mul,Nat.one_mul]
  dsimp only [i]
  rw [Nat.sub_mul,Nat.succ_mul]
  rw [Nat.succ_mul] at h₂
  omega

theorem suffix_wrap {U N : ℕ} {x : List Bool} (R : Reel U (N+1) x) :
    ∃ v, tailAt U (N+1) x N = v ++ tailAt U (N+1) x 0 ∧ v.length = N*U := by
  let a := tailAt U (N+1) x N
  refine ⟨a.take (N*U),?_,by rw [length_take,(R.lag (Nat.lt_succ_self N)).1]; omega⟩
  have h : a.drop (N*U) = tailAt U (N+1) x 0 := by
    dsimp only [a,tailAt]
    rw [drop_drop,Nat.add_sub_cancel_left,Nat.one_mul,Nat.sub_zero,Nat.succ_mul]
    have := R.size
    congr 1; omega
  rw [← h,take_append_drop]

end UTMs.Binary13

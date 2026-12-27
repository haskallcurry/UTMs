module

public import UTMs.Binary14.Solo.Step

/-!
# Packet budget

Each scan takes at most five operations per packet, including the
header. A continuing move uses 3k+4 scans, with k the base-four
logarithm of the number of records minus one.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

theorem charge_bounds (n a : ℕ) (ha : a ≤ n) :
    0 < charge n a ∧ charge n a ≤ 5*(4+n) ∧ charge n a % 2 = 0 := by
  unfold charge
  omega

theorem round_bounds (n h a e : ℕ) (hh : h ≤ n) (ha : a ≤ n) (he : e ≤ n) :
    roundCost n h a e ≤ 3*(5*(4+n)) ∧ roundCost n h a e % 2 = 0 := by
  have := charge_bounds n a ha
  have := charge_bounds n e he
  have := charge_bounds n h hh
  unfold roundCost
  omega

theorem cost_bounds (k n a e : ℕ) (hh : 4^k ≤ n) (ha : a ≤ n) (he : e ≤ n) :
    cost k n a e ≤ (3*k+3)*(5*(4+n)) ∧ cost k n a e % 2 = 0 := by
  induction k generalizing a e with
  | zero => exact round_bounds n 1 a e hh ha he
  | succ k ih =>
    have := round_bounds n _ a e hh ha he
    rw [Nat.pow_succ] at hh
    have := ih ((a+3)/4) (e/4) (by omega) (by omega) (by omega)
    rw [cost,show 3*(k+1)+3 = 3+(3*k+3) by omega,Nat.add_mul 3 (3*k+3)]
    omega

def budget (n : ℕ) := (3*depth n+4)*(5*(4+n))

theorem amount_bounds {n a : ℕ} (hn : 0 < n) (ha : a ≤ n) :
    0 < amount n a ∧ amount n a ≤ budget n ∧ amount n a % 2 = 0 := by
  have := cost_bounds (depth n) n a (n-base n) (base_lower hn) ha (Nat.sub_le _ _)
  have := charge_bounds n 0 (Nat.zero_le _)
  rw [amount,budget,show 3*depth n+4 = 3*depth n+3+1 by omega,Nat.succ_mul]
  omega

theorem cleanup_le (n : ℕ) (b : Bool) : cleanup n b ≤ budget n := by
  have := Bool.toNat_le b
  rw [budget,Nat.add_mul,cleanup]
  omega

theorem budget_mono {m n : ℕ} (h : m ≤ n) : budget m ≤ budget n := by
  have hd : depth m ≤ depth n := Nat.log_mono_right (Nat.sub_le_sub_right h _)
  exact Nat.mul_le_mul (by omega : 3*depth m+4 ≤ 3*depth n+4) (by omega)

theorem towards_le {Q : Type} {c : Binary.Config Q} {us : Memory} (hu : Stores c us)
    (d : Dir) : Poly.towards d c ≤ us.length := by
  rw [Poly.towards_stack hu.data]
  unfold Poly.stack values
  exact (List.length_filterMap_le _ _).trans (List.length_map _).le

end UTMs.Binary14.Solo

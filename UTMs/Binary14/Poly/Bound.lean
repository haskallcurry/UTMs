module

public import UTMs.Binary14.Poly.Universal
public import UTMs.Binary14.Poly.Cost

/-!
# Polynomial time on the actual binary tape

For a fixed source, let m be the number of explicitly stored cells
strictly to the left and right of the head, and t the source halt time.
The bound counts single-cell physical head moves. It is quadratic in
(t+1)(m+t+1)(1+ceil(log₂(m+t))) for each of the twelve tables.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List

def work (m t : ℕ) := (t+1) * ((depth (m+t)+1)*(m+t+1))

theorem budget_bound (m : ℕ) : budget m ≤ 324*((depth m+1)*(m+1)) := by
  have hc : m+capacity m+2 ≤ 3*(m+1) := by have := capacity_le m; omega
  have h := Nat.mul_le_mul_left (3*depth m+3) hc
  rw [show 3*depth m + 3 = 3*(depth m+1) by omega, Nat.mul_assoc 3,
    Nat.mul_assoc 3,Nat.mul_left_comm (depth m+1) 3] at h
  rw [budget, show 3*depth m + 3 = 3*(depth m+1) by omega,Nat.mul_assoc 3]
  omega

theorem bound_le (m t : ℕ) : bound m t ≤ 324*work m t := by
  rw [bound,work,Nat.mul_left_comm 324]
  exact Nat.mul_le_mul_left _ (budget_bound _)

theorem work_ge (m t : ℕ) : m+t+1 ≤ work m t := by
  have hh (n a : ℕ) : a ≤ (n+1)*a := by rw [Nat.succ_mul]; omega
  exact (hh (depth (m+t)) (m+t+1)).trans (hh _ _)

theorem work_le (m t : ℕ) : work m t ≤ (t+1)*((m+t+1)^2) := by
  have h : depth (m+t) ≤ m+t := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := m+t)).le
  rw [work,pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

theorem delay_le (p : Route) (a b z n : ℕ) (hz : z ≤ b) (hb : 2*a + 4*b ≤ n) :
    p.delay a b z ≤ n := by
  cases p <;> rename_i r <;> cases r <;> simp [Route.delay] <;> omega

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

def period := 2^(target M).rules.depth

omit [DecidableEq Q] in
theorem initial_size :
    (initial M c).data.length = 4*(size c+capacity (size c)+1) := by
  unfold initial config Parity.Controller.start Parity.Gate.initial
  simp only [Parity.Gate.initial_size,Parity.Controller.row_length,memory_size,load_size]

theorem input_size :
    (inputWord M c).length =
      2*period M + 5 + (target M).rules.cells*(4*(size c+capacity (size c)+1)) := by
  rw [inputWord,Compact.Rules.input_length,initial_size,show (initial M c).pos = 0 from rfl,
    Nat.zero_mul,Nat.add_zero,Nat.add_zero,Nat.pow_succ',period]

theorem linear_input : (inputWord M c).length ≤ 14*period M*(size c+1)+5 := by
  rw [input_size]
  have hl := capacity_le (size c)
  have he : (target M).rules.cells*(4*(size c+capacity (size c)+1)) ≤ period M*(12*size c+8) :=
    Nat.mul_le_mul (Motion.cells_le _) (by omega)
  rw [Nat.mul_add (period M) _ 8,Nat.mul_left_comm (period M) 12,Nat.mul_comm (period M) 8] at he
  rw [Nat.mul_add (14*period M), Nat.mul_one, Nat.mul_assoc 14]
  omega

def timeBound (m t : ℕ) := 150*((336*work m t)*period M)^2

/-- Only the factor P, the cyclic program length, depends on the
particular source machine. -/
theorem polynomial (m t : ℕ) :
    timeBound M m t ≤ 150*((336*((t+1)*(m+t+1)^2))*period M)^2 := by
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (work_le _ _))) _)

theorem time (p : Route) {t : ℕ} {d : Binary.Config Q}
    (hr : runFor M.step t c = some d) (hd : M.step d = none) :
    ∃ n, n ≤ timeBound M (size c) t ∧ p.Finishes (start M c) n := by
  obtain ⟨k,hk,_,hu⟩ := complete M hr hd
  obtain ⟨n,hs,hn⟩ := Motion.steps_bound (show (initial M c).pos = 0 from rfl) hu
  obtain ⟨a,b,z,hz,hb,ht⟩ := Route.halt_times _ n hs
  have he : (initial M c).data.length+k+1 ≤ 336*work (size c) t := by
    rw [initial_size]
    have := capacity_le (size c)
    have := work_ge (size c) t
    have := hk.trans (bound_le _ _)
    omega
  have hp := Nat.pow_le_pow_left (Nat.mul_le_mul_right (period M) he) 2
  have hl := delay_le p a b z n hz hb
  refine ⟨_,?_,ht p⟩
  rw [timeBound]
  unfold period at *
  omega

end UTMs.Binary14.Poly

module

public import UTMs.Binary14.Solo.Universal

/-!
# Size and running time on the binary tape

One packet per stored record and four header packets suffice. The
number of packet operations grows at most linearly in the number
of source steps, times the final row length and its logarithm.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List

def work (m t : ℕ) := 4+records m + bound m t + 1

theorem work_le (m t : ℕ) : work m t ≤ (t+1)*((15*(m+t)+21)*(m+t+6)) := by
  have hn : records m+t ≤ m+t+1 := by unfold records; omega
  have hd : depth (records m+t) ≤ m+t := by
    exact (Nat.log_le_self 4 _).trans (by omega)
  have he : budget (records m+t) ≤ (15*(m+t)+20)*(m+t+6) := by
    rw [budget,← Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega : (3*depth (records m+t)+4)*5 ≤ 15*(m+t)+20) (by omega)
  have h := Nat.mul_le_mul_left (t+1) he
  have hl : m+t+6 ≤ (t+1)*(m+t+6) := by rw [Nat.succ_mul]; omega
  rw [work,bound,show 15*(m+t)+21 = 15*(m+t)+20+1 by omega,Nat.succ_mul (15*(m+t)+20),
    Nat.mul_add (t+1)]
  omega

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

def period := 2^(rules M).depth

def timeBound (m t : ℕ) := 150*(work m t*period M)^2

theorem polynomial (m t : ℕ) :
    timeBound M m t ≤ 150*((t+1)*((15*(m+t)+21)*(m+t+6))*period M)^2 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (work_le _ _)) _)

theorem linear_input : (word M c).length ≤ (Poly.size c+7)*period M+5 := by
  have ha : (rules M).cells*(4+records (Poly.size c)) ≤ period M*(Poly.size c+5) :=
    Nat.mul_le_mul (Motion.cells_le _) (by unfold records; omega)
  rw [word_length,cells,Reduce.Plan.cells,Nat.pow_succ',Nat.zero_mul,Nat.add_zero,
    Nat.mul_comm (Poly.size c+7),show Poly.size c+7 = (Poly.size c+5)+2 by omega,
    Nat.mul_add (period M),Nat.mul_comm (period M) 2]
  unfold period rules at *
  omega

theorem file_linear : (fileWord M c).length ≤ (Poly.size c+7)*period M+12 := by
  have := linear_input M c
  rw [exported,length_append,length_replicate,Compact.Buffer.padding]
  omega

theorem time (r : Route) {t : ℕ} {d : Binary.Config Q}
    (hr : runFor M.step t c = some d) (hd : M.step d = none)
    {w : List Bool} (hw : Compact.Padding.More (Binary.input .L (word M c)) (Binary.input .L w)) :
    ∃ n, n ≤ timeBound M (Poly.size c) t ∧ r.Finishes (Binary.input .L w) n := by
  obtain ⟨k,hk,_,hu⟩ := complete M hr hd
  apply (certified M).moves_bound (active M c) r hu hw rfl (b := work (Poly.size c) t)
  rw [initial_size,work]
  omega

theorem file_time (r : Route) {t : ℕ} {d : Binary.Config Q}
    (hr : runFor M.step t c = some d) (hd : M.step d = none) :
    ∃ n, n ≤ timeBound M (Poly.size c) t ∧ r.Finishes (Binary.input .L (fileWord M c)) n :=
  time M c r hr hd (padding M c)

end UTMs.Binary14.Solo

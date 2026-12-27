module

public import UTMs.Binary14.Reduce.Universal

/-!
# Size and running time of the reduced decision program

The decision bound holds with the shorter period in place of the old
one. The proof covers byte-aligned files and all twelve return paths.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce.Decision

open List
open Poly (work initial target)

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

def period := 2^(rules M).depth

def timeBound (m t : ℕ) := 150*((336*work m t)*period M)^2

theorem period_le : period M ≤ Poly.period M := Nat.pow_le_pow_right (by decide) (smaller M)

theorem bound_le (m t : ℕ) : timeBound M m t ≤ Poly.timeBound M m t :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (period_le M)) _)

theorem polynomial (m t : ℕ) :
    timeBound M m t ≤ 150*((336*((t+1)*(m+t+1)^2))*period M)^2 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Poly.work_le _ _))) _)

theorem word_le : (word M c).length ≤ (Poly.inputWord M c).length := by
  let S := rules M
  let T := (target M).rules
  have hh : S.h ≤ T.h := by
    have := period_le M
    change 2^S.depth ≤ 2^T.depth at this
    rw [← S.depth_eq,← T.depth_eq] at this
    omega
  have hc : S.cells ≤ T.cells := Nat.mul_le_mul_left _ hh
  rw [word_length,cells,Plan.cells,Nat.pow_succ',Nat.zero_mul,Nat.add_zero,
    Nat.add_zero,Poly.input_size]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (period_le M)) _)
    (Nat.mul_le_mul_right _ hc)

theorem linear_input : (word M c).length ≤ 14*period M*(Poly.size c+1)+5 := by
  have hh : (rules M).cells ≤ period M := Motion.cells_le _
  have hl := Poly.capacity_le (Poly.size c)
  have he : (rules M).cells*(4*(Poly.size c+Poly.capacity (Poly.size c)+1)) ≤
      period M*(12*Poly.size c+8) := Nat.mul_le_mul hh (by omega)
  rw [Nat.mul_add (period M) _ 8,Nat.mul_left_comm (period M) 12,Nat.mul_comm (period M) 8] at he
  rw [word_length,cells,Plan.cells,Nat.pow_succ',Nat.zero_mul,Nat.add_zero,
    Nat.mul_add (14*period M),Nat.mul_one,Nat.mul_assoc 14]
  unfold period rules at *
  omega

theorem file_linear : (fileWord M c).length ≤ 14*period M*(Poly.size c+1)+12 := by
  have := linear_input M c
  rw [exported,length_append,length_replicate,Compact.Buffer.padding]
  omega

theorem time (r : Route) {t : ℕ} {d : Binary.Config Q}
    (hr : runFor M.step t c = some d) (hd : M.step d = none)
    {w : List Bool} (hw : Compact.Padding.More (Binary.input .L (word M c)) (Binary.input .L w)) :
    ∃ n, n ≤ timeBound M (Poly.size c) t ∧ r.Finishes (Binary.input .L w) n := by
  obtain ⟨k,hk,_,hu⟩ := Poly.complete M hr hd
  have h := (certified M).end_run (active M c) hu
  let a := (plan M).convert (table M) (initial M c)
  obtain ⟨n,hs,hn⟩ := Motion.steps_bound (show a.pos = 0 from rfl) h
  have hw' : Motion.Stops .C w n :=
    (Motion.variant_stops (.inl rfl) (w := word M c) hs).padding hw
  rw [Motion.Stops,variant_C] at hw'
  obtain ⟨x,b,z,hz,hb,ht⟩ := Route.halt_times _ n hw'
  have he : a.data.length+k+1 ≤ 336*work (Poly.size c) t := by
    rw [show a.data.length = (initial M c).data.length from length_map _,Poly.initial_size]
    have := Poly.capacity_le (Poly.size c)
    have := Poly.work_ge (Poly.size c) t
    have := hk.trans (Poly.bound_le _ _)
    omega
  have hp := Nat.pow_le_pow_left (Nat.mul_le_mul_right (period M) he) 2
  have hl := Poly.delay_le r x b z n hz hb
  refine ⟨_,?_,ht r⟩
  rw [timeBound]
  change n ≤ 75*((a.data.length+k+1)*period M)^2 at hn
  omega

theorem file_time (r : Route) {t : ℕ} {d : Binary.Config Q}
    (hr : runFor M.step t c = some d) (hd : M.step d = none) :
    ∃ n, n ≤ timeBound M (Poly.size c) t ∧ r.Finishes (Binary.input .L (fileWord M c)) n :=
  time M c r hr hd (padding M c)

end UTMs.Binary14.Reduce.Decision

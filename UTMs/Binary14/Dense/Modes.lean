module

public import UTMs.Binary14.Dense.Decision

/-!
# The four-pass and parity programs

Both programs retain their original bounds in packet operations.
Only the number of commands and cells per packet changes.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List StateTransition

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

def solo : Decision M (Solo.Token Q) where
  table := Solo.table M
  plan := Solo.plan M
  initial := Solo.initial M
  roots := Solo.roots M
  work := Solo.work
  certified := Solo.certified M
  active c := Solo.active M c
  zero _ := rfl
  small c := by rw [Solo.initial_size,Solo.records]; omega
  ends := Solo.ends M
  halts c := (Solo.packet_simulation M).halts_iff ⟨_,Solo.load_stores c,rfl⟩
  complete := by
    intro c d t ht hs
    obtain ⟨k,hk,hb,hr⟩ := Solo.complete M ht hs
    refine ⟨k,?_,hb,hr⟩
    rw [Solo.initial_size,Solo.work]; omega

def poly : Decision M (Poly.Token Q) where
  table := Reduce.Decision.table M
  plan := Reduce.Decision.plan M
  initial := Poly.initial M
  roots := Reduce.Decision.roots M
  work m t := 336*Poly.work m t
  certified := Reduce.Decision.certified M
  active c := Reduce.Decision.active M c
  zero _ := rfl
  small c := by rw [Poly.initial_size]; have := Poly.capacity_le (Poly.size c); omega
  ends c := fun h => Poly.final_pos M c h
  halts c := (Poly.packet_simulation M).halts_iff ⟨_,_,Poly.load_stores c,rfl⟩
  complete := by
    intro c d t ht hs
    obtain ⟨k,hk,hb,hr⟩ := Poly.complete M ht hs
    refine ⟨k,?_,hb,hr⟩
    rw [Poly.initial_size]
    have := Poly.capacity_le (Poly.size c)
    have := Poly.work_ge (Poly.size c) t
    have := hk.trans (Poly.bound_le _ _)
    omega

variable (c : Binary.Config Q) (r : Route)

theorem solo_polynomial {d : Binary.Config Q} {t : ℕ}
    (ht : runFor M.step t c = some d) (hs : M.step d = none) :
    let m := Poly.size c
    ∃ n, n ≤ 150*((t+1)*((15*(m+t)+21)*(m+t+6))*(solo M).period)^2 ∧
      r.Finishes (Binary.input .L ((solo M).file c)) n := by
  obtain ⟨n,hn,hr⟩ := (solo M).file_time c r ht hs
  exact ⟨n,hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    (Solo.work_le _ _)) _)),hr⟩

theorem poly_polynomial {d : Binary.Config Q} {t : ℕ}
    (ht : runFor M.step t c = some d) (hs : M.step d = none) :
    let m := Poly.size c
    ∃ n, n ≤ 150*((336*((t+1)*(m+t+1)^2))*(poly M).period)^2 ∧
      r.Finishes (Binary.input .L ((poly M).file c)) n := by
  obtain ⟨n,hn,hr⟩ := (poly M).file_time c r ht hs
  exact ⟨n,hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Poly.work_le _ _))) _)),hr⟩

end UTMs.Binary14.Dense

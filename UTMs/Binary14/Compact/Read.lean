module

public import UTMs.Binary14.Result.Arithmetic

/-!
# Reading a compact program's answer from one run of ones

If the padded row size s is smaller than the power-of-two scale H,
start with just s additional ones. At a halt the adjusted length is
s plus an odd multiple of H divisible by three. We can recover s as
the largest power of two dividing this sum. For larger rows add the
entire offset at the outset. Divisibility by three separates the cases.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open Result (oddPart oddPart_scale)

/-- Initial gap, excluding two guard ones. -/
def bias (H s : ℕ) := if s < H then s else 27*s*156*H

def clock (n : ℕ) :=
  if n%3 = 0 then oddPart n / 156
  else
    let s := n / oddPart n
    oddPart (n-s) / 156 + 27*s

def readGap (g : ℕ) :=
  let v := clock (g-3)
  v % 2^(v.log2-5)

theorem power_mod (i : ℕ) : 2^i%3 ≠ 0 := by
  induction i with
  | zero => decide
  | succ i ih => rw [Nat.pow_succ]; omega

theorem low_bit {k i j : ℕ} (h : 2^i < 2^j) :
    (2^i + (4*k+3)*39*2^j) / oddPart (2^i + (4*k+3)*39*2^j) = 2^i := by
  have hh : i < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h
  let m := (4*k+3)*39*2^(j-i-1)
  have he : 2^i + (4*k+3)*39*2^j = (1+m*2)*2^i := by
    rw [Nat.add_mul 1, Nat.one_mul, Nat.mul_assoc m 2]
    congr 1
    unfold m
    rw [Nat.mul_assoc ((4*k+3)*39), ← Nat.pow_succ', ← Nat.pow_add,
      show j-i-1+(i+1) = j by omega]
  rw [he, oddPart_scale _ _ (by omega)]
  exact Nat.mul_div_cancel_left _ (by omega)

theorem clock_correct (k i j : ℕ) :
    clock (bias (2^j) (2^i) + (4*k+3)*39*2^j) = k + 27*2^i := by
  have he : (4*k+3)*39*2^j = 3*((4*k+3)*13*2^j) := by
    rw [← Nat.mul_assoc 3, ← Nat.mul_assoc 3]
    congr 1
    omega
  unfold bias
  split
  · rename_i h
    have hc : (2^i + (4*k+3)*39*2^j)%3 ≠ 0 := by
      rw [he]; have := power_mod i; omega
    rw [clock, ite_eq_right hc]
    simp only [low_bit (k := k) h, Nat.add_sub_cancel_left, oddPart_scale _ j
      (show (4*k+3)*39%2 = 1 by omega)]
    omega
  · rw [← Nat.add_mul, show 27*2^i*156 + (4*k+3)*39 = (4*(k+27*2^i)+3)*39 by omega]
    have hc : (4*(k+27*2^i)+3)*39*2^j%3 = 0 := by
      rw [Nat.mul_assoc, show 39*2^j = 3*(13*2^j) by omega, Nat.mul_left_comm]; omega
    rw [clock, ite_eq_left hc, oddPart_scale _ j (by omega)]
    omega

theorem read_correct {g v k s t j : ℕ} (hs : ∃ i, s = 2^i)
    (hg : g = bias (2^j) s + (4*k+3)*39*2^j + 3)
    (hk : k + 27*s = 102*(s*8^t) + v) (hv : v < 2*(s*8^t)) : readGap g = v := by
  obtain ⟨i,rfl⟩ := hs
  have hp : 2*(2^i*8^t) = 2^(i+3*t+1) := by
    rw [Nat.pow_succ', Nat.pow_add, Nat.pow_mul]
  have he : k + 27*2^i = 51*2^(i+3*t+1) + v := by rw [← hp]; omega
  have hl : (k + 27*2^i).log2 = (i+3*t+1)+5 := by
    apply (Nat.log2_eq_iff (by have := Nat.two_pow_pos i; omega)).mpr
    rw [Nat.pow_succ 2 (i+3*t+1+5), Nat.pow_add 2 (i+3*t+1) 5, show (2:ℕ)^5 = 32 from rfl]
    omega
  dsimp only [readGap]
  rw [hg, Nat.add_sub_cancel, clock_correct, hl, Nat.add_sub_cancel, he, Nat.add_comm _ v,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

open Primrec in
theorem read_primrec : Primrec readGap := by
  have ho := Result.oddPart_primrec
  have hs : Primrec fun n => n / oddPart n := nat_div.comp .id ho
  have hc : Primrec clock :=
    Primrec.ite (Primrec.eq.comp (nat_mod.comp .id (const 3)) (const 0))
      (nat_div.comp ho (const 156))
      (nat_add.comp (nat_div.comp (ho.comp (nat_sub.comp .id hs)) (const 156))
        (nat_mul.comp (const 27) hs))
  have hg := hc.comp (nat_sub.comp .id (const 3))
  exact nat_mod.comp hg (Result.pow_two.comp (nat_sub.comp (Result.log_two.comp hg) (const 5)))

end UTMs.Binary14.Compact

module

public import UTMs.FourFive.Input
public import UTMs.Binary14.Result.Arithmetic

/-!
# Decoding the length of the final run of threes

The initial span pays for 27 packet steps per source letter and one
half step. The half step makes the total an odd multiple of 100h,
where 2h is a power of two. Removing factors of two cancels h.
-/

@[expose] public section

namespace UTMs.FourFive

open Binary14.Result (oddPart oddPart_scale)
open Binary14.Compact (Frame Rules)

def width (h s : ℕ) := (54*s+1)*(100*h)

def read (n : ℕ) :=
  let v := oddPart n / 50
  v % 2^(v.log2-5)

theorem read_clock {α : Type} {T : Rules α} (P : Frame T) (s k : ℕ) :
    oddPart (width P.h s + k*(200*P.h)) / 50 = k + 27*s := by
  have he : width P.h s + k*(200*P.h) =
      (50*(k+27*s)+25)*2^(P.scale+1) := by
    rw [width,Nat.pow_succ',← P.scale_eq, ← Nat.mul_assoc 2 2,
      ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.add_mul]
    congr 1
    omega
  rw [he, oddPart_scale _ _ (by omega)]
  omega

theorem read_eq {n k y s t : ℕ} (hs : ∃ i, s = 2^i) (hn : oddPart n / 50 = k + 27*s)
    (hk : k + 27*s = 102*(s*8^t) + y) (hy : y < 2*(s*8^t)) : read n = y := by
  obtain ⟨i,rfl⟩ := hs
  have hp : 2*(2^i*8^t) = 2^(i+3*t+1) := by
    rw [Nat.pow_succ', Nat.pow_add, Nat.pow_mul]
  have he : k + 27*2^i = 51*2^(i+3*t+1) + y := by rw [← hp]; omega
  have hl : (k + 27*2^i).log2 = (i+3*t+1)+5 := by
    apply (Nat.log2_eq_iff (by have := Nat.two_pow_pos i; omega)).mpr
    rw [Nat.pow_succ 2 (i+3*t+1+5), Nat.pow_add 2 (i+3*t+1) 5, show (2:ℕ)^5 = 32 from rfl]
    omega
  dsimp only [read]
  rw [hn, hl, Nat.add_sub_cancel, he, Nat.add_comm _ y, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (by omega)]

open Primrec Binary14.Result in
theorem read_primrec : Primrec read := by
  have h := nat_div.comp oddPart_primrec (const 50)
  exact nat_mod.comp h (pow_two.comp (nat_sub.comp (log_two.comp h) (const 5)))

end UTMs.FourFive

module

public import UTMs.Binary14.Result.Arithmetic

/-!
# Recovering output without an initial clock offset

For an odd initial row size s, after t source transitions the measured
clock m satisfies m + 496s = 1712s · 2^(3t) + v. The two small terms
496s and v fit below the middle of the binary expansion. Round there to
recover the leading term. Its odd part is 107s, so both s and the answer
v can be read from m alone.
-/

@[expose] public section

namespace UTMs.Binary14.Result.Repeat

def cutoff (m : ℕ) := m.log2 / 2 + 1

def rounded (m : ℕ) :=
  let d := cutoff m
  (m + 2^d) / 2^(d+1) * 2^(d+1)

def recover (m : ℕ) := m + 496*(oddPart (rounded m) / 107) - rounded m

def read (g : ℕ) := recover (oddPart (g - 3) / 18)

theorem read_clock (t : Tape Bool) : read (gap t) = recover (clock t) := rfl

open Primrec in
theorem read_primrec : Primrec read := by
  have hc : Primrec cutoff := nat_add.comp (nat_div.comp log_two (const 2)) (const 1)
  have he := pow_two.comp (nat_add.comp hc (const 1))
  have hr : Primrec rounded := nat_mul.comp (nat_div.comp (nat_add.comp .id (pow_two.comp hc)) he) he
  have hv : Primrec recover := nat_sub.comp
    (nat_add.comp .id (nat_mul.comp (const 496) (nat_div.comp (oddPart_primrec.comp hr) (const 107)))) hr
  exact hv.comp (nat_div.comp (oddPart_primrec.comp (nat_sub.comp .id (const 3))) (const 18))

variable {s t v m : ℕ}

theorem log_bounds (hs : 0 < s) (hv : v < 2^t)
    (hm : m + 496*s = 1712*s*2^(3*t) + v) :
    10 + s.log2 + 3*t ≤ m.log2 ∧ m.log2 < 12 + s.log2 + 3*t := by
  have hu : s ≤ s*2^(3*t) := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hw : v < s*2^(3*t) := hv.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (show t ≤ 3*t by omega)).trans (Nat.le_mul_of_pos_left _ hs))
  rw [Nat.mul_assoc] at hm
  have hn : m ≠ 0 := by omega
  have hb := (Nat.log2_eq_iff hs.ne').mp rfl
  have he := Nat.mul_le_mul_right (2^(3*t)) hb.1
  have hf := Nat.mul_lt_mul_of_pos_right hb.2 (Nat.two_pow_pos (3*t))
  constructor
  · apply Nat.le_of_not_gt
    change ¬ m.log2 < 10 + s.log2 + 3*t
    rw [Nat.log2_lt hn, Nat.pow_add, Nat.pow_add 2 10, Nat.mul_assoc]
    change ¬ m < 1024 * (2^s.log2 * 2^(3*t))
    omega
  · rw [Nat.log2_lt hn, show 12 + s.log2 + 3*t = 11 + (s.log2+1) + 3*t by omega,
      Nat.pow_add, Nat.pow_add 2 11, Nat.mul_assoc]
    change m < 2048 * (2^(s.log2+1) * 2^(3*t))
    omega

theorem round_multiple {h d : ℕ} (hm : m + 496*s = h*2^(d+1) + v)
    (hs : 496*s < 2^d) (hv : v < 2^d) :
    (m + 2^d) / 2^(d+1) * 2^(d+1) = h*2^(d+1) := by
  suffices (m + 2^d) / 2^(d+1) = h by rw [this]
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.succ_mul, Nat.pow_succ] at *
    omega

theorem rounded_eq (hs : 0 < s) (hb : s.log2 + 6 ≤ 2*t)
    (hv : v < 2^t) (hm : m + 496*s = 1712*s*2^(3*t) + v) :
    rounded m = (107*s)*2^(3*t+4) := by
  obtain ⟨lo, hi⟩ := log_bounds hs hv hm
  have hd : cutoff m + 1 ≤ 3*t+4 := by unfold cutoff; omega
  have hv' : v < 2^(cutoff m) := hv.trans_le (Nat.pow_le_pow_right (by decide) (by unfold cutoff; omega))
  have hs' : 496*s < 2^(cutoff m) := by
    have hu := ((Nat.log2_eq_iff hs.ne').mp rfl).2
    have h : 496*s < 2^(9+(s.log2+1)) := by
      rw [Nat.pow_add, show (2:ℕ)^9 = 512 from rfl]
      omega
    exact h.trans_le (Nat.pow_le_pow_right (by decide) (by unfold cutoff; omega))
  have hh : 1712*s*2^(3*t) = 107*s*2^(3*t+4) := by
    rw [Nat.pow_add, show (2:ℕ)^4 = 16 from rfl, ← Nat.mul_assoc, Nat.mul_assoc 107,
      Nat.mul_assoc 1712]
    omega
  rw [hh] at hm
  rw [← Nat.pow_sub_mul_pow 2 hd, ← Nat.mul_assoc] at hm ⊢
  exact round_multiple hm hs' hv'

theorem recover_eq (hs : s % 2 = 1) (hb : s.log2 + 6 ≤ 2*t)
    (hv : v < 2^t) (hm : m + 496*s = 1712*s*2^(3*t) + v) :
    recover m = v := by
  rw [recover, rounded_eq (by omega) hb hv hm, oddPart_scale _ _ (by omega),
    Nat.mul_div_cancel_left _ (by decide), Nat.pow_add, show (2:ℕ)^4 = 16 from rfl,
    ← Nat.mul_assoc, Nat.mul_assoc 107]
  rw [Nat.mul_assoc] at hm
  omega

end UTMs.Binary14.Result.Repeat

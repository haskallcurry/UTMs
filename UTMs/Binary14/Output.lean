module

public import UTMs.Binary14.Controls

/-!
# The output of a packet

The old tail has q units of space. The new data complete the prescribed
packets and leave precisely the new counter value in unused units.
-/

@[expose] public section

namespace UTMs.Binary14.Counter.Table

open List Words

variable {α : Type} [DecidableEq α] (T : Table α)

/-- Split the output just before and just after one of its fixed words. -/
theorem split_wave (x : α) {j : ℕ} (hj : j < 17) :
    ∃ l r, T.raw x = l ++ (T.wave j ++ r) ∧
      l.length = start (T.move x) j * T.h + 16*(T.number x * T.spacing) := by
  obtain ⟨ys, he⟩ := split_flat (T.stripOut (T.move x)) hj
  refine ⟨T.addrOut x false ++ T.midOut (T.move x) j,
    T.tailOut (T.move x) j ++ ys ++ T.addrOut x true, ?_, ?_⟩
  · rw [raw, midOut, he, stripOut, midOut]
    simp only [append_assoc]
  · rw [length_append, addrOut_first]
    have := T.mid_length (T.move x) hj.le
    omega

/-- A grid point belongs to a unique tile of a fixed word. -/
theorem tile_exists (x : α) {i j u : ℕ} (hi : i < T.samples)
    (hl : start (T.move x) j < u) (hr : u < start (T.move x) j + width j) :
    ∃ k < width j * T.g,
      k + T.number x * T.spacing = (u - start (T.move x) j) * T.g + i := by
  have ha := T.addr_fit x
  have hb := lt_trans hi T.spacing_gt
  have hc := T.spacing_le
  have hd := Nat.mul_le_mul_right T.g (show 1 ≤ u - start (T.move x) j by omega)
  have he := Nat.mul_le_mul_right T.g (show u - start (T.move x) j + 1 ≤ width j by omega)
  rw [Nat.one_mul] at hd
  rw [Nat.succ_mul] at he
  exact ⟨(u - start (T.move x) j) * T.g + i - T.number x * T.spacing, by omega, by omega⟩

theorem raw_at (x : α) {q t i : ℕ} (hq : q < 18) (ht : t < countOut q (T.move x))
    (hi : i < T.samples) :
    (T.raw x)[(8 * grid q t + 4)*T.h + 16*i]? = (T.code (T.write x q t))[i]? := by
  obtain ⟨j, hl, hr⟩ := covers_grid _ (grid_lt ht)
  obtain ⟨k, hk, ha⟩ := T.tile_exists x hi hl hr
  obtain ⟨l, r, hraw, hlen⟩ := T.split_wave x j.isLt
  have hv : 16*k < (T.wave j.val).length := by
    rw [wave_length, h, Nat.mul_left_comm (width j.val)]
    omega
  have hs : (8 * grid q t + 4)*T.h + 16*i = l.length + 16*k := by
    rw [hlen, h, Nat.mul_left_comm (8 * grid q t + 4),
      Nat.mul_left_comm (start (T.move x) j.val)]
    have hb := Nat.mul_sub_right_distrib (8 * grid q t + 4) (start (T.move x) j.val) T.g
    have hc := Nat.mul_le_mul_right T.g hl.le
    omega
  rw [hraw, get_inside hv hs, T.wave_at hk, T.lookup_eq hq hi hl ha]

theorem output_length (x : α) (q : ℕ) {pad : Word} (hp : pad.length = q * T.unitSize) :
    (pad ++ T.raw x).length =
      (T.out x q).length * T.period + advance q (T.move x) * T.unitSize := by
  have hd : T.period = 18 * T.unitSize := by rw [period, unitSize]; omega
  rw [length_append, hp, raw_length, length_out, hd, ← Nat.mul_assoc, Nat.mul_comm _ 18,
    ← Nat.add_mul, ← Nat.add_mul, advance_count, show q+(17+(T.move x).code) =
      17+q+(T.move x).code by omega]

/-- Inside a newly completed packet the signal at every sample site is correct. -/
theorem output_at (x : α) {pad : Word} {q t i : ℕ} (hp : pad.length = q*T.unitSize)
    (hq : q < 18) (ht : t < (T.out x q).length) (hi : i < T.samples) :
    (pad ++ T.raw x)[t*T.period + (140*T.h + 16*i)]? =
      (T.code (T.out x q)[t])[i]? := by
  have hs : t*T.period + (140*T.h + 16*i) =
      pad.length + ((8 * grid q t + 4)*T.h + 16*i) := by
    rw [hp, unitSize, period, ← Nat.mul_assoc t, ← Nat.mul_assoc q]
    have h := congrArg (· * T.h) (grid_eq hq t)
    rw [Nat.add_mul, Nat.add_mul (144*t), Nat.mul_comm 144 t] at h
    omega
  rw [hs, getElem?_append_right (by omega), Nat.add_sub_cancel_left, T.get_out _ _ _ ht,
    T.raw_at x hq (by simpa using ht) hi]

end UTMs.Binary14.Counter.Table

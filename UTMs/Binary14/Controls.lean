module

public import UTMs.Binary14.Tiles

/-!
# The two addresses and the sixteen length controls

The first address places the fixed words. The complementary address
cancels the displacement. Only the controls affect the total output size.
-/

@[expose] public section

namespace UTMs.Binary14.Counter

open List Words

def zeros (k : ℕ) := replicate k false

theorem emit_zeros (n : ℕ) (b : Bool) :
    (emit b (zeros n)).length = if b then n else 2*n := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [zeros, replicate_succ, emit_cons, length_append, ← zeros, ih]
    cases b
    · change 2 + 2*n = 2*(n+1)
      omega
    · change 1 + n = n+1
      omega

namespace Table

variable {α : Type} (T : Table α)

def addrInst : Word := zeros (16*T.spacing)
def addrProg : Program := replicate T.r T.addrInst

theorem addrProg_length : T.addrProg.length = T.r := length_replicate

theorem addrProg_cost : T.addrProg.flatten.length = T.h := by
  change (copies T.r T.addrInst).length = _
  rw [length_copies, addrInst, zeros, length_replicate, h, g, Nat.mul_left_comm]

variable [DecidableEq α]

def addrOut (x : α) (b : Bool) : Word :=
  copies (T.number x) (emit b T.addrInst) ++
  copies (T.r - T.number x) (emit (!b) T.addrInst)

theorem read_address (x : α) (b : Bool) :
    Reads T.addrProg (T.address x b) (T.addrOut x b) := by
  have t := (Reads.repeat_site T.addrInst b (T.number x)).append
    (Reads.repeat_site T.addrInst (!b) (T.r - T.number x))
  rw [replicate_append_replicate, Nat.add_sub_of_le (T.number_lt x).le] at t
  exact t

theorem addrOut_first (x : α) :
    (T.addrOut x false).length = T.h + 16*(T.number x * T.spacing) := by
  have hs := Nat.sub_add_cancel (T.number_lt x).le
  have hm := congrArg (· * T.spacing) hs
  rw [Nat.add_mul] at hm
  simp only [addrOut, length_append, length_copies, addrInst, emit_zeros, Bool.false_eq_true,
    ↓reduceIte, Bool.not_false, h, g]
  rw [Nat.mul_left_comm (T.number x) 2, Nat.mul_left_comm (T.number x) 16,
    Nat.mul_left_comm (T.r - T.number x) 16]
  omega

theorem addrOut_last (x : α) :
    (T.addrOut x true).length + 16*(T.number x * T.spacing) = 2*T.h := by
  have hm := congrArg (· * T.spacing) (Nat.sub_add_cancel (T.number_lt x).le)
  rw [Nat.add_mul] at hm
  simp only [addrOut, length_append, length_copies, addrInst, emit_zeros, Bool.false_eq_true,
    ↓reduceIte, Bool.not_true, h, g]
  rw [Nat.mul_left_comm (T.number x) 16, Nat.mul_left_comm (T.r - T.number x) 2,
    Nat.mul_left_comm (T.r - T.number x) 16]
  omega

def strip (j : ℕ) : Program := T.waveInst j :: if j < 16 then [zeros T.h] else []

def tailOut (a : Shift) (j : ℕ) : Word :=
  if j < 16 then emit (control a j) (zeros T.h) else []

def stripOut (a : Shift) (j : ℕ) : Word := T.wave j ++ T.tailOut a j

theorem read_strip (a : Shift) (j : ℕ) :
    Reads (T.strip j) (signals a j) (T.stripOut a j) := by
  rw [strip, signals, stripOut, wave, tailOut]
  apply Reads.cons
  split
  · exact .single _ _
  · exact .nil

theorem strip_length (a : Shift) (j : ℕ) :
    (T.stripOut a j).length = (width j + controlLen a j) * T.h := by
  rw [stripOut, length_append, wave_length, Nat.add_mul, tailOut, controlLen]
  by_cases hj : j < 16
  · rw [ite_eq_left hj, ite_eq_left hj, emit_zeros]; cases control a j <;> simp
  · simp [hj]

theorem strip_cost (j : ℕ) : (T.strip j).flatten.length = stripPrice j * T.g := by
  rw [strip, flatten_cons, length_append, waveInst_length, stripPrice, Nat.add_mul]
  split <;> simp [zeros, h]

def middle : Program := (range 17).flatMap T.strip

def midOut (a : Shift) (n : ℕ) : Word := (range n).flatMap (T.stripOut a)

theorem read_middle (a : Shift) : Reads T.middle (middleCode a) (T.midOut a 17) :=
  Reads.many _ _ _ _ (fun j _ => T.read_strip a j)

theorem middle_length : T.middle.length = 33 := by
  rw [← (T.read_middle .same).lengths, middleCode_length]

theorem mid_cost (n : ℕ) :
    ((range n).flatMap T.strip).flatten.length = ((range n).map stripPrice).sum * T.g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_succ, flatMap_append, flatMap_singleton, flatten_append, length_append, ih,
      strip_cost, map_append, map_singleton, sum_append, sum_singleton, Nat.add_mul]

theorem middle_cost : T.middle.flatten.length = 110*T.h := by
  rw [middle, mid_cost, fixed_cost, h]; omega

theorem mid_length {n : ℕ} (a : Shift) (hn : n ≤ 17) :
    T.h + (T.midOut a n).length = start a n * T.h := by
  induction n with
  | zero => simp only [start_zero, Nat.one_mul, midOut, range_zero, flatMap_nil, length_nil, Nat.add_zero]
  | succ n ih =>
    rw [midOut, range_succ, flatMap_append, flatMap_singleton, length_append, ← midOut,
      ← Nat.add_assoc, ih (by omega), strip_length, start_next a (by omega),
      ← Nat.add_mul, Nat.add_assoc]

/-- Word instructions and data at the nonempty sites of one packet. -/
def sites : Program := T.addrProg ++ T.middle ++ T.addrProg

def raw (x : α) : Word :=
  T.addrOut x false ++ T.midOut (T.move x) 17 ++ T.addrOut x true

theorem read_sites (x : α) : Reads T.sites (T.code x) (T.raw x) :=
  ((T.read_address x false).append (T.read_middle (T.move x))).append (T.read_address x true)

theorem sites_length : T.sites.length = T.samples := by
  rw [sites, length_append, length_append, addrProg_length, middle_length, samples]; omega

theorem sites_cost : T.sites.flatten.length = 112*T.h := by
  rw [sites, flatten_append, flatten_append, length_append, length_append, addrProg_cost,
    middle_cost]; omega

theorem raw_length (x : α) : (T.raw x).length = (17 + (T.move x).code) * T.unitSize := by
  have hm := T.mid_length (T.move x) (Nat.le_refl 17)
  rw [start_end, Nat.add_mul, Nat.mul_assoc 8] at hm
  rw [raw, length_append, length_append, addrOut_first, unitSize, Nat.add_mul,
    Nat.mul_left_comm (T.move x).code 8]
  have := T.addrOut_last x
  omega

end Table

end UTMs.Binary14.Counter

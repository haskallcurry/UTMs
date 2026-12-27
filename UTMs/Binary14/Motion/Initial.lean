module

public import UTMs.Binary14.Motion.Tiles

/-!
# Counting zeros in the initial queue

Each initial signal is paired with its complement. Hence every packet
has the same weight, even though its signal values depend on the input.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open List
open Compact (physical coded Rules columns_length)

theorem count_uniform {α : Type} {f : α → Bits} {n : ℕ} (b : Bool)
    (h : ∀ i, (f i).count b = n) (xs : List α) :
    (xs.flatMap f).count b = n*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [flatMap_cons, count_append, h, ih, length_cons, Nat.mul_succ, Nat.add_comm]

theorem zeros_count (w : Bits) : (physical w).count false = w.count false := by
  induction w with
  | nil => rfl
  | cons b w h =>
    rw [physical, flatMap_cons, count_append, ← physical, h, count_cons, Nat.add_comm]
    cases b <;> rfl

theorem coded_zeros (w : Bits) : (coded w).count false = w.length := by
  simpa only [coded, Nat.one_mul] using
    (count_uniform (n := 1) (f := Compact.dual) false (by intro i; cases i <;> rfl) w)

variable {α : Type} (T : Rules α)

theorem row_zeros (x : α) : (T.initialRow x).count false = 31*T.s := by
  rw [Rules.initialRow, Compact.tile, count_append, count_append, coded_zeros,
    columns_length T.fits (T.code_length x), replicate_zero, count_nil, Nat.sub_zero,
    count_replicate]
  simp
  omega

def zerosPerPacket := T.before + 31*T.s*T.r + 5*T.h

theorem packet_zeros (x : α) : (T.packet x).count false = zerosPerPacket T := by
  rw [Rules.packet, count_append, count_append, count_replicate, count_replicate,
    Rules.initialPanel, Compact.rows, count_uniform false (fun _ => row_zeros T x), length_range']
  rfl

def zeros (c : Counter.Cfg α) := zerosPerPacket T*c.data.length+c.pos*T.unitSize

theorem zeros_ok (c : Counter.Cfg α) : (T.payload c).count false = zeros T c := by
  rw [Rules.payload, zeros_count, count_append, count_uniform false (packet_zeros T), count_replicate]
  rfl

def cells (c : Counter.Cfg α) := T.cells*c.data.length+c.pos*(2*T.unitSize)

theorem cells_ok (c : Counter.Cfg α) : (T.payload c).length = cells T c :=
  T.payload_length _

end UTMs.Binary14.Motion

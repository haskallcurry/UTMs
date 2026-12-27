module

public import UTMs.Binary14.Compact.Build

/-!
# Four counter positions

The packet rule is the same as for the original counter, with four
positions in place of eighteen. The number of children is determined
by the wrap. Their labels can depend arbitrarily on the incoming
counter and parent.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List
open Counter (Shift)

def advance (q : ℕ) (a : Shift) := (3 + q + a.code) % 4
def count (q : ℕ) (a : Shift) := (3 + q + a.code) / 4

theorem advance_lt (q : ℕ) (a : Shift) : advance q a < 4 := Nat.mod_lt _ (by decide)

theorem advance_count (q : ℕ) (a : Shift) :
    4 * count q a + advance q a = 3 + q + a.code := Nat.div_add_mod _ _

/-- An explicit finite indexing can omit unused label combinations. -/
structure Rules (α : Type) where
  size : ℕ
  number : α → ℕ
  label : ℕ → Option α
  bound : ∀ x, number x < size
  recover : ∀ x, label (number x) = some x
  move : α → Shift
  write : α → ℕ → ℕ → α

namespace Rules

variable {α : Type} (T : Rules α)

def out (x : α) (q : ℕ) : List α := (range (count q (T.move x))).map (T.write x q)

@[simp] theorem length_out (x : α) (q : ℕ) :
    (T.out x q).length = count q (T.move x) := by simp [out]

theorem get_out (x : α) (q t : ℕ) (ht : t < (T.out x q).length) :
    (T.out x q)[t] = T.write x q t := by simp [out]

def tick : Counter.Cfg α → Option (Counter.Cfg α)
  | ⟨_, []⟩ => none
  | ⟨q, x :: xs⟩ => some ⟨advance q (T.move x), xs ++ T.out x q⟩

/-! ## Packet dimensions

There are r rows of R logical bits in the active part of a packet.
Eight groups of u rows each carry the control signals and print the
lookup table. A logical bit takes two physical cells.
-/

def rank := Nat.clog 2 ((T.size+7)/8)
def k := 3 + T.rank
def u := 2^T.rank
def r := 8*T.u
def exp := Nat.clog 2 (2*T.k+11)
def s := 2^T.exp
def width := 32*T.s
def h := 4*T.u*T.width
def scale := 8 + T.rank + T.exp
def depth := 8 + T.scale

theorem u_pos : 0 < T.u := Nat.two_pow_pos _
theorem r_pos : 0 < T.r := Nat.mul_pos (by decide) T.u_pos
theorem r_eq : T.r = 2^T.k := by rw [k, Nat.pow_add]; rfl

theorem label_lt (x : α) : T.number x < T.r := by
  have := Nat.le_pow_clog (show 1 < 2 by decide) ((T.size+7)/8)
  have := T.bound x
  unfold r u rank; omega

theorem fits : 2*T.k + 11 ≤ T.s := Nat.le_pow_clog (by decide) _
theorem s_ge : 4 ≤ T.s := by have := T.fits; omega
theorem width_pos : 0 < T.width := by have := T.s_ge; rw [width]; omega
theorem h_pos : 0 < T.h := Nat.mul_pos (Nat.mul_pos (by decide) T.u_pos) T.width_pos

theorem h_eq : T.r*T.width = 2*T.h := by
  rw [h, r, ← Nat.mul_assoc, ← Nat.mul_assoc]

theorem scale_eq : 2*T.h = 2^T.scale := by
  rw [scale, Nat.pow_add, Nat.pow_add, h, width, u, s]
  rw [show 2^8 = (2*4)*32 from rfl]
  ac_rfl

theorem depth_eq : 512*T.h = 2^T.depth := by
  rw [depth, Nat.pow_add, ← scale_eq]
  omega

end Rules

end UTMs.Binary14.Compact

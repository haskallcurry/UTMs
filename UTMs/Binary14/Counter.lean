module

public import UTMs.Binary14.Sites

/-!
# An eighteen-position counter and a queue

Each packet specifies how the counter moves. Normally the machine appends
one packet. A forward wrap gives two packets and a backward wrap gives
none. The packet contents can depend arbitrarily on the old counter and
the input packet.
-/

@[expose] public section

namespace UTMs.Binary14.Counter

open List

inductive Shift
  | down | same | up
  deriving DecidableEq, Repr

def Shift.code : Shift → ℕ
  | down => 0
  | same => 1
  | up => 2

theorem Shift.bound (a : Shift) : a.code ≤ 2 := by cases a <;> decide

def advance (q : ℕ) (a : Shift) : ℕ := (17 + q + a.code) % 18

def countOut (q : ℕ) (a : Shift) : ℕ := (17 + q + a.code) / 18

theorem advance_lt (q : ℕ) (a : Shift) : advance q a < 18 := Nat.mod_lt _ (by decide)

theorem advance_count (q : ℕ) (a : Shift) :
    18 * countOut q a + advance q a = 17 + q + a.code :=
  Nat.div_add_mod _ _

structure Table (α : Type) where
  letters : List α
  covers : ∀ x, x ∈ letters
  move : α → Shift
  write : α → ℕ → ℕ → α

structure Cfg (α : Type) where
  pos : ℕ
  data : List α
  deriving DecidableEq, Repr

variable {α : Type}

namespace Table

variable (T : Table α)

def out (x : α) (q : ℕ) : List α :=
  (range (countOut q (T.move x))).map (T.write x q)

@[simp] theorem length_out (x : α) (q : ℕ) :
    (T.out x q).length = countOut q (T.move x) := by simp [out]

theorem get_out (x : α) (q t : ℕ) (ht : t < (T.out x q).length) :
    (T.out x q)[t] = T.write x q t := by simp [out]

def tick : Cfg α → Option (Cfg α)
  | ⟨_, []⟩ => none
  | ⟨q, x :: xs⟩ => some ⟨advance q (T.move x), xs ++ T.out x q⟩

/-! ## Sizes for the word instruction compiler -/

def rank := Nat.clog 2 T.letters.length
def r := 2^T.rank
def samples := 2*T.r + 33
def logJ := Nat.clog 2 (T.samples + 1)
def spacing := 2^T.logJ
def g := T.r * T.spacing
def h := 16*T.g
def period := 144*T.h
def unitSize := 8*T.h
def costExp := 8 + (4 + (T.rank + T.logJ))

theorem r_pos : 0 < T.r := Nat.pow_pos (by decide)
theorem bound_letters : T.letters.length ≤ T.r := Nat.le_pow_clog (by decide) _
theorem spacing_gt : T.samples < T.spacing := Nat.le_pow_clog (by decide) _
theorem spacing_pos : 0 < T.spacing := lt_of_le_of_lt (Nat.zero_le _) T.spacing_gt
theorem g_pos : 0 < T.g := Nat.mul_pos T.r_pos T.spacing_pos
theorem spacing_le : T.spacing ≤ T.g := Nat.le_mul_of_pos_left _ T.r_pos

theorem samples_fit : 16 * T.samples < T.h := by
  have := T.spacing_gt
  have := T.spacing_le
  unfold h
  omega

theorem h_pos : 0 < T.h := lt_of_le_of_lt (Nat.zero_le _) T.samples_fit
theorem period_pos : 0 < T.period := Nat.mul_pos (by decide) T.h_pos

theorem cost_power : 256 * T.h = 2^T.costExp := by
  rw [costExp, Nat.pow_add, Nat.pow_add 2 4, Nat.pow_add 2 T.rank]
  rfl

variable [DecidableEq α]

def number (x : α) := T.letters.idxOf x

theorem number_lt (x : α) : T.number x < T.r :=
  lt_of_lt_of_le (idxOf_lt_length_iff.mpr (T.covers x)) T.bound_letters

theorem get_number (x : α) : T.letters[T.number x]? = some x :=
  getElem?_idxOf (T.covers x)

theorem addr_fit (x : α) : T.number x * T.spacing + T.spacing ≤ T.g := by
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right T.spacing (T.number_lt x)

end Table

end UTMs.Binary14.Counter

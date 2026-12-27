module

public import UTMs.Binary14.Schedule

/-!
# Decoding a request inside a fixed word

A tile index tells us which input packet shifted the word, which counter
value was present, which output packet is requested, and which of its
sample sites to print. The inverse formulas let us compute a single tile
without enumerating the requests of the whole alphabet.
-/

@[expose] public section

namespace UTMs.Binary14.Counter

open List Words

def signals (a : Shift) (j : ℕ) : Word :=
  true :: if j < 16 then [control a j] else []

def middleCode (a : Shift) : Word := (range 17).flatMap (signals a)

theorem middleCode_length (a : Shift) : (middleCode a).length = 33 := by
  cases a <;> decide

/-- Two small numbers whose sum vanishes modulo r determine one another. -/
theorem inverse_mod {r u x : ℕ} (hx : x < r) (h : (u + x) % r = 0) :
    (r - u % r) % r = x := by
  rw [← Nat.mod_add_mod] at h
  have hu := Nat.mod_lt u (by omega : 0 < r)
  by_cases hh : u % r + x < r
  · rw [Nat.mod_eq_of_lt hh] at h
    rw [show u % r = 0 by omega, Nat.sub_zero, Nat.mod_self]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    rw [show r - u % r = x by omega, Nat.mod_eq_of_lt hx]

namespace Table

variable {α : Type} [DecidableEq α] (T : Table α)

/-- The first address and its complement occupy the two ends of the code. -/
def address (x : α) (b : Bool) : Word :=
  replicate (T.number x) b ++ replicate (T.r - T.number x) (!b)

def code (x : α) : Word :=
  T.address x false ++ middleCode (T.move x) ++ T.address x true

theorem address_length (x : α) (b : Bool) : (T.address x b).length = T.r := by
  rw [address, length_append, length_replicate, length_replicate]
  have := T.number_lt x
  omega

@[simp] theorem code_length (x : α) : (T.code x).length = T.samples := by
  rw [code, length_append, length_append, address_length, address_length, middleCode_length,
    samples]
  omega

def decode (k : ℕ) := (T.r - (k / T.spacing) % T.r) % T.r

/-- The first bit of tile k in fixed word j. Unused addresses can print zero. -/
def lookup (j k : ℕ) : Bool :=
  match T.letters[T.decode k]? with
  | none => false
  | some x =>
    let w := (k + T.number x * T.spacing) / T.g + start (T.move x) j
    let t := w / 144
    let q := (140 + 144*t - w) / 8
    (T.code (T.write x q t))[k % T.spacing]?.getD false

theorem decode_eq {x : α} {k a i : ℕ} (hi : i < T.samples)
    (hk : k + T.number x * T.spacing = a*T.g + i) :
    T.decode k = T.number x ∧ k % T.spacing = i ∧
    (k + T.number x * T.spacing) / T.g = a := by
  have hi' := lt_trans hi T.spacing_gt
  refine ⟨?_, ?_, ?_⟩
  · apply inverse_mod (T.number_lt x)
    rw [← Nat.add_mul_div_right _ _ T.spacing_pos, hk, g, ← Nat.mul_assoc,
      Nat.add_comm _ i, Nat.add_mul_div_right _ _ T.spacing_pos, Nat.div_eq_of_lt hi',
      Nat.zero_add, Nat.mul_mod_left]
  · rw [← Nat.add_mul_mod_self_right k (T.number x) T.spacing, hk, g, ← Nat.mul_assoc,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi']
  · rw [hk, Nat.add_comm, Nat.add_mul_div_right _ _ T.g_pos,
      Nat.div_eq_of_lt (lt_of_lt_of_le hi' T.spacing_le), Nat.zero_add]

/-- At every requested tile, the decoded instruction is the prescribed bit. -/
theorem lookup_eq {x : α} {q t j k i : ℕ} (hq : q < 18) (hi : i < T.samples)
    (hs : start (T.move x) j < 8 * grid q t + 4)
    (hk : k + T.number x * T.spacing =
      (8 * grid q t + 4 - start (T.move x) j) * T.g + i) :
    some (T.lookup j k) = (T.code (T.write x q t))[i]? := by
  obtain ⟨hx, hx', hw⟩ := T.decode_eq hi hk
  have h := grid_eq hq t
  have ht : (8*grid q t+4)/144 = t := by omega
  have hq' : (140+144*t-(8*grid q t+4))/8 = q := by omega
  rw [lookup, hx, get_number]
  simp only [hw, Nat.sub_add_cancel hs.le, ht, hq', hx']
  rw [getElem?_eq_getElem (by rw [code_length]; exact hi)]
  rfl

end Table

end UTMs.Binary14.Counter

module

public import UTMs.Binary14.Access.Sites
public import UTMs.Binary14.Result.Universal

/-!
# Reading the packed program one bit at a time
-/

@[expose] public section

namespace UTMs.Binary14.Access

open List Words Result Counter Grill13

def programBit (n x y : ℕ) (p : Bool) : ℕ → Program → Bool
  | _, [] => false
  | a, w :: ws => siteBit n x y p a w ^^ programBit n x y p (a+(w.length+1)) ws

variable {z x y : ℕ} {p : Bool} {ws : Program}

theorem selected_program (hy : y < 2^z) (hw : price ws < 2^z) (a : ℕ) :
    selected (pos (2^z) x y p) ((2^z+2^z)*a) (commands (2^z) ws) =
      programBit (2^z) x y p a ws := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [price_cons] at hw
    have hu : w.length ≤ 2^z := by omega
    rw [commands, flatMap_cons, selected_append, selected_site hy hu, site_length w hu,
      Nat.mul_comm (w.length+1), ← Nat.mul_add, ← commands, ih (by omega), programBit]

theorem packed_program (hw : price ws = 2^z) (hx : x < 2^z) (hy : y < half z) (p : Bool) :
    (encode (depth z) (commands (half z) ws))[pos (half z) x y p]? =
      some (programBit (half z) x y p 0 ws) := by
  have hp := Bool.toNat_le p
  have hm := Nat.mul_le_mul_left (half z + half z) (show x+1 ≤ 2^z by omega)
  rw [Nat.mul_succ] at hm
  have hl : 2^depth z = (half z+half z) * 2^z := by
    rw [depth, Nat.add_comm z, Nat.pow_add, Nat.pow_succ 2 (z+1), Nat.mul_two, half]
  have hi : pos (half z) x y p < 2^depth z := by rw [pos, hl]; omega
  rw [packed_bit (program_size hw) hi]
  have hu : price ws < half z := hw ▸ half_gt z
  exact congrArg some (selected_program (x := x) (p := p) (z := z+1) hy hu 0)

variable {α : Type} [DecidableEq α] (T : Table α)

/-- A bit of the program used by the output compiler. -/
theorem program_bit (hx : x < 2^T.costExp) (hy : y < half T.costExp) (p : Bool) :
    (Encoding.program T)[pos (half T.costExp) x y p]? =
      some (programBit (half T.costExp) x y p 0 T.program) :=
  packed_program T.program_cost hx hy p

theorem site_first {w : Word} (hw : w.length ≤ 2^z) (hy : y < 2^z) (p : Bool) (a : ℕ) :
    siteBit (2^z) 0 y p a w = (p && (y == 2^z-1)) := by
  have hz (u : ℕ) : covers u 0 = true := by simp [covers]
  cases p
  · simp [siteBit, pairBit, hz]
  · simp only [siteBit, pairBit, hz, Bool.true_and, Bool.and_true, ite_true]
    have he := parity.add (2^z-w.length) w.length (fun j => covers j y)
    rw [Nat.sub_add_cancel hw, parity.full hy] at he
    exact he.symm

theorem program_first (hw : price ws < 2^z) (hy : y < 2^z) (p : Bool) (a : ℕ) :
    programBit (2^z) 0 y p a ws = (decide (ws.length%2=1) && (p && (y == 2^z-1))) := by
  rw [← parity.const]
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [price_cons] at hw
    rw [programBit, site_first (by omega : w.length ≤ 2^z) hy p a, ih (by omega),
      length_cons, parity.cons]

/-- Every low coordinate contributes once per site. The number of
sites in a packet program is even, so the first H packed bits vanish. -/
theorem first_row (i : ℕ) (hi : i < half T.costExp + half T.costExp) :
    (Encoding.program T)[i]? = some false := by
  let p := decide (i%2 = 1)
  have he : pos (half T.costExp) 0 (i/2) p = i := by
    simp [pos, p, Bool.toNat]; split <;> omega
  have hy : i/2 < half T.costExp := by omega
  have h₀ : price T.program < half T.costExp := T.program_cost ▸ half_gt _
  have hn : T.program.length%2 ≠ 1 := by rw [T.program_length, Table.period]; omega
  rw [← he, program_bit T (Nat.two_pow_pos _) hy, half, program_first (z := T.costExp+1) h₀ hy]
  simp [hn]

end UTMs.Binary14.Access

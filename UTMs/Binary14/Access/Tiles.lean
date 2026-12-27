module

public import UTMs.Binary14.Access.Low
public import UTMs.Binary14.Access.Scan

/-!
# Mask contributed by one tile

The variable bits of a tile lie in its first or last few positions.
Each position uses the same low test and the group's shared high mask.
-/

@[expose] public section

namespace UTMs.Binary14.Access

open List Words Counter

def selectedBits (w : Word) (f : ℕ → Bool) :=
  parity w.length (fun i => w[i]?.getD false && f i)

theorem selectedBits_append (u v : Word) (f : ℕ → Bool) :
    selectedBits (u++v) f =
      (selectedBits u f ^^ selectedBits v (fun i => f (u.length+i))) := by
  rw [selectedBits, length_append, parity.add]
  congr 1
  · apply parity.congr
    intro i hi
    rw [getElem?_append_left hi]
  · apply parity.congr
    intro i _
    rw [getElem?_append_right (by omega : u.length ≤ u.length+i), Nat.add_sub_cancel_left]

theorem selectedBits_const (m : ℕ) (b : Bool) (f : ℕ → Bool) :
    selectedBits (replicate m b) f = (b && parity m f) := by
  rw [selectedBits, length_replicate, ← parity.and]
  apply parity.congr
  intro i hi
  simp [hi]

def ones (j : ℕ) := if exceptional j then 4 else 3

def offset (j : ℕ) (b : Bool) := if b then 0 else weight j - ones j

theorem selectedBits_tile (j : ℕ) (b : Bool) (f : ℕ → Bool) :
    selectedBits (tile j b) f = parity (ones j) (fun u => f (offset j b + u)) := by
  unfold tile offset
  unfold weight ones
  cases b <;> cases exceptional j <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    selectedBits_append, selectedBits_const, length_replicate, Bool.true_and,
    Bool.false_and, Bool.xor_false, Bool.false_xor, Nat.zero_add]

theorem offset_bound (j : ℕ) (b : Bool) {u : ℕ} (hu : u < ones j) :
    offset j b + u < weight j := by
  unfold offset ones weight at *
  cases b <;> cases h : exceptional j <;> simp [h] at * <;> omega

theorem weight_bound (j : ℕ) : weight j ≤ 16 := by
  rw [weight]; split <;> decide

/-- Cache the low positions of every tile independent of the selected group. -/
def tileMask (J a x y j i : ℕ) (b : Bool) :=
  bits (ones j) (fun u => low J (a%J) (x%J) (y%J) (weight j*i + (offset j b + u)))

def highPart (J a b x y j c : ℕ) :=
  high (a/J+weight j*c) (b/J+weight j*c) (x/J) (y/J) (pattern (x/J)) (pattern (y/J))

theorem dot_tile (a b x y j c : ℕ) (v : Bool)
    {J ℓ i : ℕ} (hJ : J = 2^ℓ) (hb : J ∣ b) (hi : i < J) :
    dot (tileMask J a x y j i v) (highPart J a b x y j c) =
      selectedBits (tile j v) (fun t => test a b x y ((c*J+i)*weight j+t)) := by
  rw [tileMask, dot_sum, selectedBits_tile]
  apply parity.congr
  intro u hu
  have hd : weight j*i + (offset j v + u) < 16*J := by
    have h₁ := Nat.mul_le_mul_left (weight j) (show i+1 ≤ J by omega)
    rw [Nat.mul_succ] at h₁
    have h₂ := Nat.mul_le_mul_right J (weight_bound j)
    have h₃ := offset_bound j v hu
    omega
  rw [highPart, dot_low a b x y _ hJ hb hd]
  rw [Nat.add_mul, Nat.mul_comm i (weight j), Nat.mul_comm c J, Nat.mul_assoc,
    Nat.mul_comm c (weight j), Nat.add_assoc]

variable {α : Type} [DecidableEq α] (T : Table α)

theorem inst_at {j k i : ℕ} (hk : k < width j * T.g) (hi : i < weight j) :
    (T.waveInst j)[k*weight j+i]? = (tile j (T.lookup j k))[i]? := by
  obtain ⟨ys, he⟩ := split_flat (fun z => tile j (T.lookup j z)) hk
  rw [Table.waveInst, he]
  exact get_inside (by rw [tile_length]; exact hi) (by
    rw [uniform_length (m := weight j) (fun _ => tile_length _ _), length_range, Nat.mul_comm])

theorem select_inst (j : ℕ) (f : ℕ → Bool) :
    selectedBits (T.waveInst j) f =
      parity (width j*T.r) (fun c => parity T.spacing (fun i =>
        selectedBits (tile j (T.lookup j (c*T.spacing+i)))
          (fun t => f ((c*T.spacing+i)*weight j+t)))) := by
  have h : (T.waveInst j).length = (width j*T.r*T.spacing)*weight j := by
    rw [Table.waveInst_length, Table.g, Nat.mul_assoc (width j) T.r, Nat.mul_comm _ (weight j),
      Nat.mul_assoc, Nat.mul_comm (weight j)]
  rw [selectedBits, h, parity.group, parity.group (width j*T.r) T.spacing]
  apply parity.congr
  intro c hc
  apply parity.congr
  intro i hi
  have hk : c*T.spacing+i < width j*T.g := by
    have hl := Nat.mul_le_mul_right T.spacing hc
    rw [Nat.succ_mul] at hl
    rw [Table.g, ← Nat.mul_assoc]
    omega
  rw [selectedBits, tile_length]
  apply parity.congr
  intro u hu
  rw [inst_at T hk hu]

end UTMs.Binary14.Access

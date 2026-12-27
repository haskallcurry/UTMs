module

public import UTMs.Binary14.Access.Groups
public import UTMs.Binary14.Access.Tiles

/-!
# Even packed indices and the full program reader

The large instruction words become groups of tiles. The value for
each group is obtained from the counter table and a cache of masks.
None of the arrays has size proportional to the expanded program.
-/

@[expose] public section

namespace UTMs.Binary14.Access

open List Words Result Counter

def groupSum (L : Shape) (read : ReadGroup) : Wave := fun x y a m j =>
  let lo := tileMask L.J a x y j
  let cache := buildCache L.r L.J lo
  let startA := a/L.J
  let startB := (L.n-m)/L.J
  let stride := weight j
  let u := x/L.J
  let v := y/L.J
  let xp := pattern u
  let yp := pattern v
  finish (bits (width j*L.r) (fun c =>
    let h := high (startA+stride*c) (startB+stride*c) u v xp yp
    if h = 0 then 0 else read j c cache &&& h))

/-- All indices contributing here lie in rows a through a+m. -/
def even (L : Shape) (read : ReadGroup) : Wave := fun x y a m j =>
  if a+m < x then false else groupSum L read x y a m j

theorem covers_false {i x : ℕ} (h : i < x) : covers i x = false := by
  exact beq_eq_false_iff_ne.mpr (ne_of_lt (lt_of_le_of_lt Nat.and_le_left h))

theorem change_skip {a x : ℕ} {w : Word} (h : a+w.length < x) (n y : ℕ) :
    change n x y false a w = false := by
  simp only [change, siteBit, base, Bool.false_and, Bool.false_xor, Bool.xor_false]
  apply parity.empty
  intro i hi
  simp [pairBit, covers_false (by omega : a+i < x), covers_false (by omega : a+i+1 < x)]

variable {α : Type} [DecidableEq α] (T : Table α)

omit [DecidableEq α] in
theorem multiple (j : ℕ) :
    T.spacing ∣ half T.costExp - width j*T.g*weight j := by
  apply Nat.dvd_sub
  · have he : T.logJ ≤ T.costExp + 1 := by rw [Table.costExp]; omega
    exact pow_dvd_pow 2 he
  · rw [Table.g]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _

theorem even_eq : Correct T (even (shape T) (groups T)) := by
  intro x y a m j hm _ _ _
  have hw : (T.waveInst j).length = m := by
    rw [Table.waveInst_length, hm, Nat.mul_assoc, Nat.mul_comm (weight j), ← Nat.mul_assoc]
  rw [even]
  split
  · rename_i h
    exact (change_skip (by rwa [hw]) _ _).symm
  let b := half T.costExp-m
  let lo := tileMask T.spacing a x y j
  let hi := highPart T.spacing a b x y j
  let run := fun c => groups T j c (buildCache T.r T.spacing lo)
  have he : groupSum (shape T) (groups T) x y a m j =
      finish (bits (width j*T.r) (fun c => run c &&& hi c)) := by
    unfold groupSum
    dsimp only
    apply congrArg finish
    apply congrArg (bits (width j*T.r))
    funext c
    change (if hi c = 0 then 0 else run c &&& hi c) = (run c &&& hi c)
    split <;> simp_all only [Nat.and_zero]
  have he' : change (half T.costExp) x y false a (T.waveInst j) =
      selectedBits (T.waveInst j) (test a b x y) := by
    simp only [change, siteBit, base, pairBit, selectedBits, test, Bool.false_and,
      Bool.false_xor, Bool.xor_false, Bool.false_eq_true, ite_false, hw, Bool.and_comm,
      Bool.and_left_comm, Bool.and_assoc, b]
  rw [he, finish_sum, he', select_inst]
  apply parity.congr
  intro c _
  rw [show run c = groups T j c (buildCache T.r T.spacing lo) by rfl, groups_dot]
  apply parity.congr
  intro i hi'
  exact dot_tile a b x y j c _ (show T.spacing = 2^T.logJ by rfl)
    (by rw [show b = half T.costExp - m from rfl, hm]; exact multiple T j) hi'

/-- The executable program reader agrees at every position with first
constructing the entire command stream and then packing it. -/
theorem program_read {i : ℕ} (hi : i < 2^depth T.costExp) :
    (Encoding.program T)[i]? =
      some (bit (shape T) (even (shape T) (groups T)) i) :=
  bit_eq (even_eq T) hi

end UTMs.Binary14.Access

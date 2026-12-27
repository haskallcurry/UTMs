module

public import UTMs.Binary13.Normal

/-!
# Three output blocks per clean input block

Only the third output block may be marked. The choice between two
adjacent sampling positions changes its first token. The remaining
eleven samples are the same in both cases.
-/

@[expose] public section

namespace UTMs.Binary13

def skip (z : Bool) (i : ℕ) := if i < 8 ∨ (i = 8 ∧ z) then i else i+1

theorem skip_lt (z : Bool) {i : ℕ} (hi : i < 12) : skip z i < 14 := by
  unfold skip; split <;> omega

theorem skip_mono (z : Bool) {i j : ℕ} (h : i < j) : skip z i < skip z j := by
  unfold skip; split_ifs <;> omega

theorem three :
    ∀ z : Bool, ∀ i : Fin 12, (!phase (raw (tile false)) (skip z i.val)) =
      signature (tile (if i.val < 8 then false else z)) (i.val%4+1) := by decide

namespace Scale

def col (S : Scale) (i : ℕ) := S.pump + i/(36*S.w)
def sub (S : Scale) (i : ℕ) := 12*S.w + i%(36*S.w)

theorem sub_bound (S : Scale) (i : ℕ) : 12*S.w ≤ S.sub i ∧ S.sub i < S.u := by
  have := S.wide
  have := Nat.mod_lt i (show 0 < 36*S.w by omega)
  unfold sub u; omega

theorem col_bound (S : Scale) {j : ℕ} (hj : j < S.middle) :
    S.pump ≤ S.col (j/12) ∧ S.col (j/12) < S.last := by
  have hw := S.wide
  have hh := Nat.mul_le_mul_right S.w S.room
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc S.pump, Nat.mul_assoc 8,Nat.mul_assoc S.last] at hh
  have hi := Nat.div_add_mod (j/12) (36*S.w)
  have hc : S.interior*S.u ≤ 2*S.r*S.u := slot_le (Nat.sub_le _ _)
  rw [u] at hc
  have hj' := Nat.div_add_mod j 12
  unfold middle u at hj
  unfold col
  constructor
  · exact Nat.le_add_right _ _
  · by_contra! h
    have := Nat.mul_le_mul_right (36*S.w) h
    linarith [Nat.zero_le (j % 12),Nat.zero_le (j/12 % (36*S.w))]

theorem col_mono (S : Scale) {i j : ℕ} (h : i < j) :
    S.col i*S.u+S.sub i < S.col j*S.u+S.sub j := by
  have hh := Nat.div_le_div_right h.le (c := 36*S.w)
  rcases Nat.eq_or_lt_of_le hh with he|hl
  · have hi := Nat.div_add_mod i (36*S.w)
    have hj := Nat.div_add_mod j (36*S.w)
    rw [he] at hi
    unfold col sub
    rw [he]; omega
  · exact slot_lt (by unfold col; omega) (S.sub_bound _).2

end Scale

namespace Address

variable {S : Scale} {A E : Type} (K : Address S A E) (f : Rule A E)

noncomputable def tap (j : ℕ) := skip (K.ink f (3*(j/12)+2)) (j%12)

theorem tap_lt (j : ℕ) : K.tap f j < 14 := skip_lt _ (Nat.mod_lt _ (by decide))

theorem tap_sig {j : ℕ} (hj : j < S.middle) :
    (!phase (raw (tile false)) (K.tap f j)) = signature (K.body f) (j+1) := by
  have hh : j/4 < S.interior*S.u := by unfold Scale.middle at hj; omega
  have he : K.ink f (j/4) =
      (if j%12 < 8 then false else K.ink f (3*(j/12)+2)) := by
    split
    · cases h : K.ink f (j/4)
      · rfl
      · have := K.ink_align f h; omega
    · rw [show j/4 = 3*(j/12)+2 by omega]
  have h := three (K.ink f (3*(j/12)+2)) ⟨j%12,by omega⟩
  dsimp only at h
  rw [body,show j+1 = 4*(j/4)+(j%12%4+1) by omega,strip_sig _ hh (by omega),he]
  exact h

end Address

end UTMs.Binary13

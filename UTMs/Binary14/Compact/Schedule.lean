module

public import UTMs.Binary14.Compact.Panel

/-!
# Locating the child panels

The control pulse weights put each required lookup region at 30 + 39j
units plus the address shift. The shift disappears when we select the
rows beginning at r - x. Thus the panel starts at 32 + 39j, independent
of both the address and the shift direction.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List
open Counter (Shift)

/-- End of the first g groups before the adjustment for the address. -/
def cut (a : Shift) : ℕ → ℕ
  | 0 => 0
  | g+1 => cut a g + leadUnits a g + 4

def location (a : Shift) (g : ℕ) := cut a g + leadUnits a g

theorem end_cut (a : Shift) : cut a 7 + 5 = (3+a.code)*39 := by cases a <;> decide

theorem located (a : Shift) {j : ℕ} (hj : j < 3+a.code) :
    select a j < 7 ∧ location a (select a j) = 30 + 39*j := by
  have hb := a.bound
  have hh : ∀ i : Fin 5, i.val < 3+a.code →
      select a i < 7 ∧ location a (select a i) = 30 + 39*i.val := by cases a <;> decide
  exact hh ⟨j, by omega⟩ hj

namespace Rules

variable {α : Type} (T : Rules α)

theorem cut_length (x : α) {g : ℕ} (hg : g ≤ 7) :
    ((range g).flatMap (T.groupOut x)).length = cut (T.move x) g*T.h +
      (if g = 0 then 0 else T.number x*T.width) := by
  induction g with
  | zero => simp [cut]
  | succ g ih =>
    rw [range_succ, flatMap_append, flatMap_singleton, length_append, ih (by omega),
      groupOut, ite_eq_left (show g < 7 from hg), length_append, head_length _ _ hg, region_length,
      cut, Nat.add_mul, Nat.add_mul, ite_eq_right (Nat.succ_ne_zero g)]
    split_ifs <;> omega

theorem raw_length (x : α) :
    (T.raw x).length = ((3+(T.move x).code)*39)*T.h := by
  rw [raw, range_succ, flatMap_append, flatMap_singleton, length_append, cut_length _ _ le_rfl,
    groupOut, ite_eq_right (by decide), ite_eq_right (by decide), ← end_cut, Nat.add_mul]
  have := T.last_length x
  omega

theorem raw_region (x : α) {l : ℕ} (hl : l < 7) :
    At (T.raw x) (location (T.move x) l*T.h + T.number x*T.width) (T.region l) := by
  let p := (range l).flatMap (T.groupOut x)
  have he : location (T.move x) l*T.h + T.number x*T.width =
      (p ++ T.headOut x l).length := by
    unfold p
    rw [length_append, head_length _ _ hl, location, Nat.add_mul,
      cut_length _ _ hl.le]
    split_ifs <;> omega
  rw [he, raw, show 8 = l+1+(8-(l+1)) by omega, range_add, range_succ,
    flatMap_append, flatMap_append, flatMap_singleton, groupOut, ite_eq_left hl,
    ← append_assoc]
  exact At.middle _ _ _

theorem raw_panel (x : α) {q t : ℕ} (hq : q < 4) (ht : t < (T.out x q).length) :
    ∃ w, T.Panel (T.out x q)[t] w ∧ At (T.raw x) ((32 + 39*grid q t)*T.h) w := by
  have hb : t < count q (T.move x) := by simpa only [length_out] using ht
  obtain ⟨hl, he⟩ := located (T.move x) (grid_bounds hb)
  obtain ⟨w, hw, hi⟩ := T.lookup x hq ht
  have h := (T.raw_region x hl).trans hi
  rw [he, Nat.sub_mul, h_eq] at h
  have hb' := Nat.mul_le_mul_right T.width (T.label_lt x).le
  rw [h_eq] at hb'
  have he' : (30+39*grid q t)*T.h + T.number x*T.width + (2*T.h - T.number x*T.width) =
      (32+39*grid q t)*T.h := by rw [Nat.add_mul, Nat.add_mul]; omega
  rw [he'] at h
  exact ⟨_, hw, h⟩

end Rules

end UTMs.Binary14.Compact

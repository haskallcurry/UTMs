module

public import UTMs.Binary14.Dense.Program

/-!
# Where the strip lands

The selected strip begins at (30+39j)h plus the parent number.
Adding the partial packet and the reversed address puts the requested
panel at a fixed offset of the t-th output packet.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact

namespace Book.Fits

variable {B : Book} (hf : B.Fits) {y : Mark} (hy : y.number < B.shape.n)
include hf hy

theorem cut_length {g : ℕ} (hg : g ≤ 7) :
    ((range g).flatMap (B.out y)).length =
      cut y.shift g*B.shape.h+(if g = 0 then 0 else y.number) := by
  induction g with
  | zero => simp [cut]
  | succ g ih =>
    rw [range_succ,flatMap_append,flatMap_singleton,length_append,ih (by omega),
      out,ite_eq_left (show g < 7 from hg),length_append,Shape.head_length _ _ hy hg,hf.strip_length,
      cut,Nat.add_mul,Nat.add_mul,ite_eq_right (Nat.succ_ne_zero g)]
    split_ifs <;> omega

theorem raw_length : (B.raw y).length = ((3+y.shift.code)*39)*B.shape.h := by
  rw [raw,range_succ,flatMap_append,flatMap_singleton,length_append,hf.cut_length hy le_rfl,out,
    ite_eq_right (lt_irrefl 7),append_nil,ite_eq_right (by decide),← end_cut,Nat.add_mul]
  have := B.shape.last_length y hy
  omega

theorem raw_strip {l : ℕ} (hl : l < 7) :
    At (B.raw y) (location y.shift l*B.shape.h+y.number) (B.strip l) := by
  let p := (range l).flatMap (B.out y)
  have he : location y.shift l*B.shape.h+y.number = (p ++ B.shape.head y l).length := by
    unfold p
    rw [length_append,Shape.head_length _ _ hy hl,location,Nat.add_mul,hf.cut_length hy hl.le]
    split_ifs <;> omega
  rw [he,raw,show 8 = l+1+(8-(l+1)) by omega,range_add,range_succ,flatMap_append,flatMap_append,
    flatMap_singleton,out,ite_eq_left hl,← append_assoc]
  exact At.middle _ _ _

end Book.Fits

variable {α : Type} (T : Rules α)

theorem mark_lt (x : α) : (mark T x).number < (book T).shape.n :=
  Nat.lt_succ_of_le (bound T x)

theorem expose (x : α) {q t : ℕ} (hq : q < 4) (ht : t < (T.out x q).length)
    {w : Bits} (hw : w.length = q*(39*(book T).shape.h)) :
    let S := (book T).shape
    ∃ v, S.Panel (mark T (T.out x q)[t]) v ∧
      At (w ++ (book T).raw (mark T x)) (t*(156*S.h)+S.before) v := by
  have hb : t < Compact.count q (T.move x) := by simpa only [Rules.length_out] using ht
  obtain ⟨hl,he⟩ := located (T.move x) (grid_bounds hb)
  obtain ⟨u,hu,hi⟩ := lookup T x hq ht
  have hh := (((fits T).raw_strip (mark_lt T x) hl).trans hi).left w
  let S := (book T).shape
  have eq : q*(39*S.h)+((30+39*grid q t)*S.h+T.number x+(S.extra+(last T-T.number x))) =
      t*(156*S.h)+S.before := by
    have hg : q*39+(30+39*grid q t) = t*156+147 := by unfold grid; omega
    have h := congrArg (· * S.h) hg
    rw [Nat.add_mul,Nat.add_mul (t*156),Nat.mul_assoc q,Nat.mul_assoc t] at h
    have := bound T x
    have := S.before_ok
    have he' : S.extra+(S.panel+last T) = 8*S.f := S.extra_ok
    have : S.h = 2*S.f := rfl
    omega
  rw [hw,show (mark T x).shift = T.move x from rfl,he,show (mark T x).number = T.number x from rfl,
    eq] at hh
  exact ⟨_,hu,hh⟩

end UTMs.Binary14.Dense

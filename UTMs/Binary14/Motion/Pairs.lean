module

public import UTMs.Binary14.Motion.Tiles

/-!
# Replacing lookup tiles by bit counts

In a group of dual signals a false bit gives 0111, a true bit 1101.
Both have length four with a single zero. Changing a signal from
true to false adds four to the doubled pair count, even in context.
It therefore suffices to count true signals across an entire area.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open List
open Compact (Rules dual coded)

namespace Stats

def extra (v : Stats) (n : ℕ) := mk v.zeros v.ones (v.twice + 4*n)

theorem extra_append (a b : Stats) (n m : ℕ) :
    extra a n ++ extra b m = extra (a ++ b) (n+m) := by
  change app _ _ = extra (app _ _) _
  simp only [extra,app,Stats.mk.injEq,true_and]
  omega

theorem append_extra (a b : Stats) (n : ℕ) : extra a n ++ b = extra (a ++ b) n := by
  have hh := extra_append a b n 0
  simpa [extra] using hh

def base := logical (dual true)

theorem dual_ok (b : Bool) : logical (dual b) = extra base (!b).toNat := by
  cases b <;> rfl

theorem duals_ok (w : Bits) : logical (coded w) = extra (repeated w.length base) (w.count false) := by
  induction w with
  | nil => simp [extra,repeated,logical,coded,Compact.physical,ofBits,nil]
  | cons b w ih =>
    rw [coded,flatMap_cons,← coded,logical_app,dual_ok,ih,extra_append,length_cons,repeated_succ,
      count_cons,Nat.add_comm (!b).toNat]
    cases b <;> rfl

def common (s a : ℕ) := repeated s base ++ solid a ++ blanks (30*s-a)

theorem common_ok {s a : ℕ} {w : Bits} (hw : w.length = s) :
    line s a w = extra (common s a) (w.count false) := by
  rw [line,duals_ok,hw,append_extra,append_extra,common]

end Stats

def ones (T : Rules α) (l : ℕ) :=
  ((range' 0 (2*T.r)).map fun i => (T.bits l i).count true).sum

theorem bit_partition (w : Bits) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp only [count_cons,length_cons] <;> simp <;> omega

theorem bit_sum (T : Rules α) (l : ℕ) (xs : List ℕ) :
    (xs.map (fun i => (T.bits l i).count false)).sum +
      (xs.map (fun i => (T.bits l i).count true)).sum = xs.length*T.s := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have := bit_partition (T.bits l i)
    rw [T.bits_length] at this
    simp only [map_cons,sum_cons,length_cons,Nat.succ_mul]
    omega

theorem lines_ok (T : Rules α) (l : ℕ) (xs : List ℕ) :
    Stats.join (fun i => Stats.line T.s (T.fill l) (T.bits l i)) xs =
      Stats.extra (Stats.repeated xs.length (Stats.common T.s (T.fill l)))
        (xs.map (fun i => (T.bits l i).count false)).sum := by
  induction xs with
  | nil => simp [Stats.join,Stats.extra,Stats.repeated,Stats.nil]
  | cons i xs ih =>
    rw [Stats.join,Stats.common_ok (T.bits_length _ _),ih,Stats.extra_append,
      length_cons,Stats.repeated_succ,map_cons,sum_cons]

def fromOnes (T : Rules α) (l n : ℕ) :=
  Stats.extra (Stats.repeated (2*T.r) (Stats.common T.s (T.fill l))) (2*T.r*T.s-n)

theorem area_count (T : Rules α) (l : ℕ) : area T l = fromOnes T l (ones T l) := by
  have h := bit_sum T l (range' 0 (2*T.r))
  rw [length_range'] at h
  rw [area,lines_ok,length_range',fromOnes,ones,← h,Nat.add_sub_cancel]

end UTMs.Binary14.Motion

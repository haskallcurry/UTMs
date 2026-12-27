module

public import UTMs.Binary14.Access.Masks
public import UTMs.Binary14.Lookup

/-!
# Looking up a coded symbol with prefix XORs

Each address consists of two constant intervals. A prefix table gives
the masks for an arbitrary interval in two reads. There are only three
control words, so they can be evaluated once for all labels.
-/

@[expose] public section

namespace UTMs.Binary14.Access

open List Counter

def sums (m : ℕ) (f : ℕ → ℕ) : Array ℕ :=
  ((range m).scanl (fun u i => u ^^^ f i) 0).toArray

theorem sums_get {i m : ℕ} (hi : i ≤ m) (f : ℕ → ℕ) :
    (sums m f).getD i 0 = bits i f := by
  rw [sums, Array.getD_eq_getD_getElem?, getElem?_toArray, getElem?_scanl,
    length_range, ite_eq_left hi, take_range, Nat.min_eq_left hi, Option.getD_some]
  clear hi
  induction i with
  | zero => rfl
  | succ i ih => rw [range_succ, foldl_append, ih, bits_succ]; rfl

def interval (s : Array ℕ) (a m : ℕ) := s.getD a 0 ^^^ s.getD (a+m) 0

theorem interval_dot {a m n : ℕ} (h : a+m ≤ n) (f : ℕ → ℕ) (v : ℕ) :
    dot (interval (sums n f) a m) v = parity m (fun i => dot (f (a+i)) v) := by
  rw [interval, sums_get (by omega : a ≤ n), sums_get h, dot_xor, dot_sum, dot_sum,
    parity.add, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- Mask for the true bits of an interval, using its list representation. -/
def intervalList (s : Array ℕ) : ℕ → List Bool → ℕ
  | _, [] => 0
  | a, b :: w =>
    (if b then interval s a 1 else 0) ^^^ intervalList s (a+1) w

theorem interval_append (s : Array ℕ) (a : ℕ) (u w : List Bool) :
    intervalList s a (u++w) =
      (intervalList s a u ^^^ intervalList s (a+u.length) w) := by
  induction u generalizing a with
  | nil => simp [intervalList]
  | cons b u ih =>
    rw [cons_append, intervalList, ih, intervalList, Nat.xor_assoc, length_cons]
    rw [show a+1+u.length = a+(u.length+1) by omega]

theorem interval_const (s : Array ℕ) (a n : ℕ) (b : Bool) :
    intervalList s a (replicate n b) = if b then interval s a n else 0 := by
  induction n generalizing a with
  | zero => simp [intervalList, interval]
  | succ n ih =>
    rw [replicate_succ, intervalList, ih]
    cases b
    · simp
    · simp only [ite_true, interval, show a+1+n = a+(n+1) by omega]
      rw [Nat.xor_assoc, ← Nat.xor_assoc _ _ (s.getD (a+(n+1)) 0), Nat.xor_self, Nat.zero_xor]

theorem intervalList_dot {a m : ℕ} {w : List Bool} (h : a+w.length ≤ m) (f : ℕ → ℕ) (v : ℕ) :
    dot (intervalList (sums m f) a w) v =
      parity w.length (fun i => w[i]?.getD false && dot (f (a+i)) v) := by
  induction w generalizing a with
  | nil => exact dot_zero _
  | cons b w ih =>
    rw [length_cons] at h
    rw [intervalList, dot_xor, ih (by omega), length_cons, parity.cons]
    simp only [getElem?_cons_zero, Option.getD_some, getElem?_cons_succ, Nat.add_zero,
      show ∀ i, a+1+i = a+(i+1) from fun i => by omega]
    cases b
    · simp [dot_zero]
    · simp [interval_dot (by omega : a+1 ≤ m), parity]

theorem intervalList_pad {n J : ℕ} {w : List Bool} (h : w.length ≤ n) (hJ : n ≤ J)
    (f : ℕ → ℕ) (v : ℕ) :
    dot (intervalList (sums n f) 0 w) v =
      parity J (fun i => w[i]?.getD false && dot (f i) v) := by
  rw [intervalList_dot (by omega : 0+w.length ≤ n)]
  simp only [Nat.zero_add]
  have he := parity.add w.length (J-w.length) (fun i => w[i]?.getD false && dot (f i) v)
  rw [Nat.add_sub_of_le (by omega : w.length ≤ J)] at he
  rw [he, parity.empty (n := J-w.length) (by intro i _; simp), Bool.xor_false]

structure Cache where
  defaultMask : ℕ
  partials : Array ℕ
  fixed : Array ℕ

def buildCache (r J : ℕ) (f : ℕ → Bool → ℕ) : Cache :=
  let s := sums (2*r+33) (fun i => f i false ^^^ f i true)
  let z := bits J (fun i => f i false)
  let g := fun a => z ^^^ intervalList s r (middleCode a)
  ⟨z, s, #[g .down, g .same, g .up]⟩

def Cache.read (c : Cache) (r y : ℕ) (a : Shift) :=
  c.fixed.getD a.code 0 ^^^ interval c.partials y (r-y) ^^^ interval c.partials (r+33) y

variable {α : Type} [DecidableEq α] (T : Table α)

theorem read_eq (J : ℕ) (f : ℕ → Bool → ℕ) (x : α) :
    (buildCache T.r J f).read T.r (T.number x) (T.move x) =
      (buildCache T.r J f).defaultMask ^^^ intervalList (buildCache T.r J f).partials 0 (T.code x) := by
  have he : (buildCache T.r J f).fixed.getD (T.move x).code 0 =
      (buildCache T.r J f).defaultMask ^^^ intervalList (buildCache T.r J f).partials T.r
        (middleCode (T.move x)) := by
    cases T.move x <;> rfl
  rw [Cache.read, he, Table.code, interval_append, interval_append, length_append,
    Table.address_length, middleCode_length, Nat.zero_add, Nat.zero_add]
  simp only [Table.address, interval_append, length_replicate, interval_const,
    Bool.false_eq_true, ite_false, Bool.not_false, Bool.not_true, ite_true, Nat.zero_xor,
    Nat.xor_zero, Nat.zero_add]
  have swap (a b c d : ℕ) :
      (((a ^^^ b) ^^^ c) ^^^ d) = (a ^^^ ((c ^^^ b) ^^^ d)) := by
    rw [Nat.xor_assoc a b, Nat.xor_comm b, Nat.xor_assoc]
  exact swap _ _ _ _

theorem read_dot (f : ℕ → Bool → ℕ) (x : α) (v : ℕ) :
    dot ((buildCache T.r T.spacing f).read T.r (T.number x) (T.move x)) v =
      parity T.spacing (fun i => dot (f i ((T.code x)[i]?.getD false)) v) := by
  rw [read_eq, dot_xor]
  let g := fun i => f i false ^^^ f i true
  change (dot (bits T.spacing (fun i => f i false)) v ^^
    dot (intervalList (sums T.samples g) 0 (T.code x)) v) = _
  rw [dot_sum, intervalList_pad (T.code_length x).le T.spacing_gt.le, ← parity.xor]
  apply parity.congr
  intro i _
  rw [show g i = (f i false ^^^ f i true) by rfl, dot_xor]
  cases (T.code x)[i]?.getD false <;> simp

end UTMs.Binary14.Access

module

public import UTMs.Binary14.Compact.Rows

/-!
# Printing sixteen lookup tiles per input row

A group contains u input rows. A single group prints 16u = 2r rows,
which is a complete lookup region. Only the first input row performs
a control operation before it prints.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List

theorem rows_blocks (f : ℕ → Bits) (i n k : ℕ) :
    (range' i n).flatMap (fun j => rows f (k*j) k) = rows f (k*i) (k*n) := by
  induction n generalizing i with
  | zero => simp [rows]
  | succ n ih =>
    rw [range'_succ, flatMap_cons, ih, Nat.mul_add k i, Nat.mul_one,
      Nat.mul_succ k n, Nat.add_comm (k*n), rows_add]

theorem Build.row {p u v : Bits} {a i n : ℕ} (h : Build p u v a)
    (w : Bits) (hw : At w i u) (hl : w.length = n)
    (lo : ℕ) (hlo : lo ≤ i) :
    Build (idle (i-lo) ++ p ++ idle ((n-lo)-(i-lo)-u.length)) (w.drop lo) v a :=
  h.pad _ (hw.suffix _ hlo) (by rw [length_drop, hl])

namespace Rules

variable {α : Type} (T : Rules α)

def ink (l : ℕ) := 33*T.s + T.fill l
def sheet (l i : ℕ) := tileProg T.s (T.fill l) (T.bits l i)
def sixteen (l j : ℕ) := (range' (16*j) 16).flatMap (T.sheet l)

theorem sixteen_ok (l j : ℕ) :
    Build (T.sixteen l j) (replicate (16*(T.s+2)) false)
      (rows (T.line l) (16*j) 16) (T.ink l * 16) := by
  have h := Build.many (range' (16*j) 16) (T.sheet l) (fun _ => replicate (T.s+2) false)
    (T.line l) (T.ink l) (fun i _ => tile_prog (T.bits_length _ i) (T.fill_bound _))
  have he (xs : List ℕ) : xs.flatMap (fun _ => replicate (T.s+2) false) =
      replicate (xs.length*(T.s+2)) false := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [flatMap_cons, ih, replicate_append_replicate, length_cons, Nat.succ_mul, Nat.add_comm]
  rw [he, length_range'] at h
  exact h

def press (l j : ℕ) := T.sixteen l j ++ idle (T.width - 8*T.s - 16*(T.s+2))

theorem press_ok {w : Bits} (hw : T.Row w) (l j : ℕ) :
    Build (T.press l j) (w.drop (8*T.s)) (rows (T.line l) (16*j) 16) (T.ink l * 16) := by
  have h := (T.sixteen_ok l j).row w hw.zeros hw.length (8*T.s) le_rfl
  rw [Nat.sub_self, Nat.sub_zero, length_replicate] at h
  exact h

def rest (l i n : ℕ) :=
  (range' i n).flatMap fun j => idle (8*T.s) ++ T.press l j

theorem rest_ok {f : ℕ → Bits} (hf : ∀ i, T.Row (f i)) (l i n : ℕ) :
    Build (T.rest l i n) (rows f i n) (rows (T.line l) (16*i) (16*n)) (T.ink l * 16 * n) := by
  have h := Build.many (range' i n) (fun j => idle (8*T.s) ++ T.press l j) f
    (fun j => rows (T.line l) (16*j) 16) (T.ink l*16) (by
      intro j _
      have h := (skip ((f j).take (8*T.s))).append (T.press_ok (hf j) l j)
      rw [length_take, (hf j).length, Nat.min_eq_left (show 8*T.s ≤ T.width by rw [width]; omega),
        take_append_drop, nil_append, Nat.zero_add] at h
      exact h)
  rw [length_range', rows_blocks] at h
  exact h

/-- Fill the first 8s positions with the instructions for a group.
All unused positions consume a bit without writing. -/
def lead (g : ℕ) (p : Bits) :=
  idle (2*offset T.k g) ++ p ++ idle (8*T.s - 2*offset T.k g - 2*slots T.k g)

theorem lead_ok {w p v : Bits} {x : α} {a g : ℕ} (hw : T.Row w) (hg : g < 8)
    (hs : T.Signals g x w) (h : Build p (coded (T.code x g)) v a) :
    Build (T.lead g p) (w.take (8*T.s)) v a := by
  have hh := offset_mono T.k hg
  rw [offset_eight] at hh
  have := T.fits
  have hcut : 2*offset T.k g + (coded (T.code x g)).length ≤ 8*T.s := by
    rw [coded_length, code_length]; omega
  have he : (w.take (8*T.s)).length = 8*T.s := by
    rw [length_take, hw.length, width, Nat.min_eq_left (by omega)]
  have t := h.pad _ (At.take hs _ hcut) he
  rw [coded_length, code_length] at t
  exact t

def group (l : ℕ) (p : Bits) := T.lead l p ++ T.press l 0 ++ T.rest l 1 (T.u-1)

theorem group_ok {f : ℕ → Bits} (hf : ∀ i, T.Row (f i)) {p v : Bits} {x : α} {a l : ℕ}
    (hl : l < 7) (hs : T.Signals l x (f 0)) (h : Build p (coded (T.code x l)) v a) :
    Build (T.group l p) (rows f 0 T.u) (v ++ T.region l) (a + T.ink l * 16 * T.u) := by
  have h₀ := (T.lead_ok (hf 0) (by omega) hs h).append (T.press_ok (hf 0) l 0)
  rw [take_append_drop] at h₀
  have h₁ := h₀.append (T.rest_ok hf l 1 (T.u-1))
  have hu := T.u_pos
  rw [Nat.mul_zero, Nat.mul_one, append_assoc v, ← rows_add (T.line l) 0 16,
    show 16+16*(T.u-1) = 2*T.r by rw [r]; omega,
    show a + T.ink l*16 + T.ink l*16*(T.u-1) = a + T.ink l*16*T.u by
      rw [Nat.mul_sub, Nat.mul_one]
      have := Nat.le_mul_of_pos_right (T.ink l * 16) hu
      omega] at h₁
  rw [show rows f 0 T.u = f 0 ++ rows f 1 (T.u-1) by
    conv_lhs => rw [show T.u = (T.u-1)+1 by omega, rows, range'_succ, flatMap_cons]
    rfl]
  exact h₁

/-- The eighth group only performs the complementary address scan. -/
def lastGroup (p : Bits) := T.lead 7 p ++ idle (T.width*T.u-8*T.s)

theorem lastGroup_ok {f : ℕ → Bits} (hf : ∀ i, T.Row (f i)) {p v : Bits} {x : α} {a : ℕ}
    (hs : T.Signals 7 x (f 0)) (h : Build p (coded (T.code x 7)) v a) :
    Build (T.lastGroup p) (rows f 0 T.u) v a := by
  have hu := T.u_pos
  have hw : (rows f 0 T.u).take (8*T.s) = (f 0).take (8*T.s) := by
    conv_lhs => rw [show T.u = (T.u-1)+1 by omega, rows, range'_succ, flatMap_cons]
    rw [take_append_of_le_length (by rw [(hf 0).length, width]; omega)]
  have hv := T.lead_ok (hf 0) (by decide) hs h
  rw [← hw] at hv
  have ht := hv.append (skip ((rows f 0 T.u).drop (8*T.s)))
  rw [take_append_drop, length_drop, rows_length (fun i => (hf i).length),
    append_nil, Nat.add_zero] at ht
  exact ht

end Rules

end UTMs.Binary14.Compact

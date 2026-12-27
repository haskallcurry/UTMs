module

public import UTMs.Binary14.Dense.Stroke

/-!
# Transposed signal storage

Each of n candidate addresses contributes one bit to each plane. A
displacement i makes the i-th bits appear at positions 0,n,2n,... of
the input. The program can skip the other positions unconditionally.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact

structure Band (n : ℕ) (bs w : Bits) : Prop where
  length : w.length = bs.length*n
  signal : ∀ i (hi : i < bs.length), w[i*n]? = some bs[i]

def scan (n : ℕ) (ps : List Stroke) :=
  ps.flatMap fun s => s.cmd ++ idle (n-1)

def Scans (n : ℕ) (ps : List Stroke) (bs v : Bits) (a : ℕ) : Prop :=
  ∀ w, Band n bs w → Build (scan n ps) w v a

variable {n : ℕ}

theorem Scans.one (hn : 0 < n) (s : Stroke) (b : Bool) :
    Scans n [s] [b] (s.reply b) s.cost := by
  intro w h
  have hh := h.signal 0 (by simp)
  have hl := h.length
  rw [length_singleton,Nat.one_mul] at hl
  cases w with
  | nil => simp at hl; omega
  | cons c cs =>
    simp only [Nat.zero_mul,getElem?_cons_zero,Option.some.injEq,getElem_cons_zero] at hh
    subst c
    have hc := (s.ok b).append (skip cs)
    rw [length_cons] at hl
    rw [scan,flatMap_singleton]
    rw [show cs.length = n-1 by omega,append_nil,Nat.add_zero] at hc
    exact hc

theorem Scans.append {ps qs : List Stroke} {u w v z : Bits} {a b : ℕ}
    (h : Scans n ps u v a) (k : Scans n qs w z b) :
    Scans n (ps ++ qs) (u ++ w) (v ++ z) (a+b) := by
  intro y f
  have hl := f.length
  rw [length_append,Nat.add_mul] at hl
  have hf : Band n u (y.take (u.length*n)) := by
    refine ⟨by rw [length_take,Nat.min_eq_left (by omega)],?_⟩
    intro i hi
    have he := f.signal i (by rw [length_append]; omega)
    rw [getElem_append_left hi] at he
    by_cases hn : n = 0
    · simp [hn] at hl; simp [hl] at he
    rw [getElem?_take,ite_eq_left (Nat.mul_lt_mul_of_pos_right hi (by omega)),he]
  have hg : Band n w (y.drop (u.length*n)) := by
    refine ⟨by rw [length_drop]; omega,?_⟩
    intro i hi
    have he := f.signal (u.length+i) (by rw [length_append]; omega)
    rw [getElem_append_right (by omega),Nat.add_mul] at he
    simp only [Nat.add_sub_cancel_left] at he
    rw [getElem?_drop,he]
  have hr := (h _ hf).append (k _ hg)
  rw [take_append_drop] at hr
  rw [scan,flatMap_append]
  exact hr

def spread (n : ℕ) (bs : Bits) := bs.flatMap (fun b => b :: replicate (n-1) false)

theorem spread_length (hn : 0 < n) (bs : Bits) : (spread n bs).length = bs.length*n := by
  rw [spread,Counter.uniform_length (m := n) (by intro; rw [length_cons,length_replicate]; omega),
    Nat.mul_comm]

theorem spread_ok (hn : 0 < n) (bs : Bits) : Band n bs (spread n bs) := by
  refine ⟨spread_length hn _,?_⟩
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rintro (_|i) hi
    · rw [Nat.zero_mul]; rfl
    · rw [spread,flatMap_cons,Nat.succ_mul,getElem?_append_right (by simp; omega),
        length_cons,length_replicate,show i*n+n-(n-1+1) = i*n by omega,getElem_cons_succ]
      exact ih i (by simpa using hi)

def plane (xs : List Bits) (j : ℕ) := xs.map fun v => v[j]?.getD false

def planes (xs : List Bits) (m : ℕ) := (range m).flatMap (plane xs)

@[simp] theorem planes_length (xs : List Bits) (m : ℕ) :
    (planes xs m).length = m*xs.length := by
  rw [planes,Counter.uniform_length (m := xs.length) (by intro; simp [plane]),
    length_range,Nat.mul_comm]

theorem planes_get (xs : List Bits) (m i j : ℕ) (hi : i < xs.length) (hj : j < m) :
    (planes xs m)[i+j*xs.length]? = some (xs[i][j]?.getD false) := by
  rw [show m = j+1+(m-(j+1)) by omega,planes,range_add,flatMap_append,← planes,
    getElem?_append_left (by rw [planes_length,Nat.succ_mul]; omega),planes,range_succ,
    flatMap_append,flatMap_singleton,← planes,getElem?_append_right (by rw [planes_length]; omega),
    planes_length,Nat.add_sub_cancel,plane,getElem?_map,getElem?_eq_getElem hi]
  rfl

theorem planes_ok {xs : List Bits} {i m : ℕ} (hi : i < xs.length) (hm : xs[i].length = m)
    (tail : Bits) (ht : tail.length = i) :
    Band xs.length xs[i] ((planes xs m ++ tail).drop i) := by
  refine ⟨by rw [length_drop,length_append,planes_length,hm,ht]; omega,?_⟩
  intro j hj
  rw [getElem?_drop,getElem?_append_left (by
    rw [planes_length]
    have := Nat.mul_le_mul_right xs.length (show j+1 ≤ m by omega)
    rw [Nat.succ_mul] at this
    omega),planes_get _ _ _ _ hi (by omega),getElem?_eq_getElem hj]
  rfl

end UTMs.Binary14.Dense

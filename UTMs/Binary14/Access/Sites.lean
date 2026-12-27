module

public import UTMs.Binary14.Access.Sum
public import UTMs.Binary14.Interpreter

/-!
# Where each word instruction contributes to the packed program

Write H = 2n. Number each pair within a row of H commands by t.
An idle pair places both D commands in the same row. An active pair
always places its odd D in the next row. Its even D is in the current
row or the next row according to the instruction bit.
-/

@[expose] public section

namespace UTMs.Binary14.Access

open List Words

def pos (n x y : ℕ) (p : Bool) := (n+n)*x + (2*y+p.toNat)

theorem pos_false (n x y : ℕ) : pos n x y false = (n+n)*x + 2*y := rfl
theorem pos_true (n x y : ℕ) : pos n x y true = pos n x y false + 1 := by
  simp [pos, Nat.add_assoc]

theorem selected_zeros (i a k : ℕ) :
    selected i a (replicate k false) = false := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => rw [replicate_succ, selected, ih]; simp

theorem selected_run (i a k : ℕ) : selected i a (cmds k) = covers (a+k) i := by
  simp [cmds, selected_append, selected_zeros, selected]

def pairBit (x y : ℕ) (p : Bool) (a t : ℕ) (b : Bool) : Bool :=
  covers t y && (if p then covers (a+1) x else
    b && (covers a x ^^ covers (a+1) x))

variable {z x y a t : ℕ} {p : Bool}

theorem covers_pos (hy : y < 2^z) (ht : t < 2^z) (a x : ℕ) (b p : Bool) :
    covers (pos (2^z) a t b) (pos (2^z) x y p) =
      (covers a x && covers t y && (b || !p)) := by
  have hp := Bool.toNat_le p
  have hb := Bool.toNat_le b
  rw [pos, pos, ← Nat.mul_two, ← Nat.pow_succ]
  rw [covers_split (d := z+1) (by rw [Nat.pow_succ]; omega) (by rw [Nat.pow_succ]; omega),
    show covers (2*t+b.toNat) (2*y+p.toNat) = (covers t y && covers b.toNat p.toNat) from
      covers_split (d := 1) (by omega : p.toNat < 2^1) (by omega : b.toNat < 2^1) t y,
    Bool.and_assoc]
  have h : covers b.toNat p.toNat = (b || !p) := by cases b <;> cases p <;> rfl
  rw [h]

theorem selected_idle (hy : y < 2^z) (ht : t < 2^z) :
    selected (pos (2^z) x y p) (pos (2^z) a t false) idle =
      (p && covers a x && covers t y) := by
  rw [idle, selected_append, selected_run, selected_run, show (cmds 0).length = 1 by rfl,
    Nat.add_zero, Nat.add_zero, ← pos_true, covers_pos hy ht, covers_pos hy ht]
  cases p <;> simp

theorem selected_sample (hy : y < 2^z) (ht : t < 2^z) (b : Bool) :
    selected (pos (2^z) x y p) (pos (2^z) a t false) (sample (2^z) b) =
      pairBit x y p a t b := by
  let n := 2^z
  have h : pos n a t false + (n+n) = pos n (a+1) t false := by
    rw [pos_false, pos_false, Nat.mul_succ]; omega
  have h' : pos n a t false + 1 + (n+n) = pos n (a+1) t true := by
    rw [pos_true, ← h]; omega
  have h'' : (cmds (n+n)).length = n+n+1 := by simp [cmds]
  cases b
  · rw [sample, ite_eq_right (by decide), selected_append, selected_run, selected_run, h,
      h'', Nat.add_zero, ← Nat.add_assoc, h, ← pos_true, covers_pos hy ht, covers_pos hy ht]
    cases p <;> simp [pairBit, Bool.and_comm]
  · rw [sample, ite_eq_left rfl, selected_append, selected_run, selected_run,
      show (cmds 0).length = 1 by rfl, Nat.add_zero, h', covers_pos hy ht, covers_pos hy ht]
    rw [pairBit]
    cases p <;> cases covers a x <;> cases covers (a+1) x <;> cases covers t y <;> rfl

theorem selected_pad (hy : y < 2^z) {m : ℕ} (ht : t+m ≤ 2^z) :
    selected (pos (2^z) x y p) (pos (2^z) a t false) (copies m idle) =
      (p && covers a x && parity m (fun j => covers (t+j) y)) := by
  induction m generalizing t with
  | zero => simp [selected]
  | succ m ih =>
    rw [copies_succ, selected_append, selected_idle hy (by omega : t < 2^z),
      show pos (2^z) a t false + idle.length = pos (2^z) a (t+1) false by
        rw [pos_false, pos_false, show idle.length = 2 by rfl]; omega,
      ih (by omega), parity.cons]
    simp only [Nat.add_zero, show ∀ j, t+1+j = t+(j+1) from fun j => by omega]
    cases (p && covers a x) <;> simp

theorem selected_samples (hy : y < 2^z) {w : Word} (ht : t+w.length ≤ 2^z) :
    selected (pos (2^z) x y p) (pos (2^z) a t false) (w.flatMap (sample (2^z))) =
      parity w.length (fun j => pairBit x y p (a+j) (t+j) (w[j]?.getD false)) := by
  induction w generalizing a t with
  | nil => rfl
  | cons b w ih =>
    rw [length_cons] at ht
    have hl : (sample (2^z) b).length = 2^z+2^z+2 := by
      cases b <;> simp [sample, cmds]
    rw [flatMap_cons, selected_append, selected_sample hy (by omega : t < 2^z),
      show pos (2^z) a t false + (sample (2^z) b).length =
          pos (2^z) (a+1) (t+1) false by
        rw [pos_false, pos_false, hl, Nat.mul_succ]; omega,
      ih (by omega), length_cons, parity.cons]
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.getD_some,
      List.getElem?_cons_succ, show ∀ j, t+1+j = t+(j+1) from fun j => by omega,
      show ∀ j, a+1+j = a+(j+1) from fun j => by omega]

/-- At most one term for each bit of the word and one for the idle prefix. -/
def siteBit (n x y : ℕ) (p : Bool) (a : ℕ) (w : Word) : Bool :=
  (p && covers a x && parity (n-w.length) (fun j => covers j y)) ^^
    parity w.length (fun j => pairBit x y p (a+j) (n-w.length+j) (w[j]?.getD false))

theorem selected_site (hy : y < 2^z) {w : Word} (hw : w.length ≤ 2^z) :
    selected (pos (2^z) x y p) ((2^z+2^z)*a) (site (2^z) w) =
      siteBit (2^z) x y p a w := by
  have hs : (2^z+2^z)*a = pos (2^z) a 0 false := by simp [pos]
  rw [site, selected_append, hs, selected_pad hy (by omega),
    show pos (2^z) a 0 false + (copies (2^z-w.length) idle).length =
      pos (2^z) a (2^z-w.length) false by
        rw [pos_false, pos_false, length_copies, show idle.length = 2 by rfl]; omega,
    selected_samples hy (by omega)]
  simp [siteBit]

end UTMs.Binary14.Access

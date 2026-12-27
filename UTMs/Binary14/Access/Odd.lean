module

public import UTMs.Binary14.Access.Carry
public import UTMs.Binary14.Access.Program

/-!
# Odd packed indices

Compare the commands at a site with an equally long word of D's.
For an odd mask the difference depends only on the length of the
instruction. Three counts over simultaneous masks suffice.
-/

@[expose] public section

namespace UTMs.Binary14.Access

open List Words

/-- All-D rows in the interval [a, a+m). -/
def base (n x y : ℕ) (p : Bool) (a m : ℕ) :=
  p && (y == n-1) && parity m (fun i => covers (a+i) x)

/-- Difference between the contribution of a site and the all-D rows. -/
def change (n x y : ℕ) (p : Bool) (a : ℕ) (w : Word) :=
  siteBit n x y p a w ^^ base n x y p a (w.length+1)

def odd (S n x y a m : ℕ) : Bool :=
  let d := S-1-(a+m)
  (covers a x && count m 0 0 y) ^^
    ((y == n-1) && count m d x 0) ^^ count m d x y

variable {z k m a x y : ℕ}

theorem count_tail (hy : y < 2^k) (hm : m ≤ 2^k) :
    count m 0 0 y = parity m (fun i => covers (2^k-m+i) y) := by
  rw [count_eq, ← parity.reverse m (fun i => covers (2^k-m+i) y)]
  apply parity.congr
  intro i hi
  rw [show 2^k-m+(m-1-i) = 2^k-1-i by omega, ← clear_complement (by omega : 2^k-1-i < 2^k) hy, show 2^k-1-(2^k-1-i) = i by omega]
  simp [clear]

theorem idle_count (hy : y < 2^k) (hm : m ≤ 2^k) :
    parity (2^k-m) (fun i => covers i y) = ((y == 2^k-1) ^^ count m 0 0 y) := by
  have he := parity.add (2^k-m) m (fun i => covers i y)
  rw [Nat.sub_add_cancel hm, parity.full hy, ← count_tail hy hm] at he
  rw [he, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem count_rows (hx : x < 2^z) (ha : a+m < 2^z) :
    count m (2^z-1-(a+m)) x 0 = parity m (fun i => covers (a+i+1) x) := by
  rw [count_eq, ← parity.reverse m (fun i => covers (a+i+1) x)]
  apply parity.congr
  intro i hi
  rw [← clear_complement (by omega : a+(m-1-i)+1 < 2^z) hx,
    show 2^z-1-(a+(m-1-i)+1) = 2^z-1-(a+m)+i by omega]
  simp [clear]

theorem count_both (hx : x < 2^z) (hy : y < 2^k) (ha : a+m < 2^z) (hm : m ≤ 2^k) :
    count m (2^z-1-(a+m)) x y =
      parity m (fun i => covers (2^k-m+i) y && covers (a+i+1) x) := by
  rw [count_eq, ← parity.reverse m (fun i => covers (2^k-m+i) y && covers (a+i+1) x)]
  apply parity.congr
  intro i hi
  rw [show 2^k-m+(m-1-i) = 2^k-1-i by omega, ← clear_complement (by omega : 2^k-1-i < 2^k) hy, show 2^k-1-(2^k-1-i) = i by omega,
    ← clear_complement (by omega : a+(m-1-i)+1 < 2^z) hx,
    show 2^z-1-(a+(m-1-i)+1) = 2^z-1-(a+m)+i by omega]

theorem odd_eq (hx : x < 2^z) (hy : y < 2^k) {w : Word}
    (ha : a+w.length < 2^z) (hm : w.length ≤ 2^k) :
    odd (2^z) (2^k) x y a w.length = change (2^k) x y true a w := by
  simp only [odd, change, siteBit, pairBit, base, Bool.true_and, ite_true]
  rw [idle_count hy hm, parity.cons w.length (fun i => covers (a+i) x), Nat.add_zero]
  simp only [← Nat.add_assoc]
  rw [← count_both hx hy ha hm, ← count_rows hx ha]
  generalize covers a x = u
  generalize (y == 2^k-1) = v
  generalize count w.length 0 0 y = s
  generalize count w.length (2^z-1-(a+w.length)) x 0 = t
  generalize count w.length (2^z-1-(a+w.length)) x y = r
  cases u <;> cases v <;> cases s <;> cases t <;> cases r <;> rfl

theorem change_zero (m n x y a : ℕ) : change n x y false a (replicate m false) = false := by
  simp [change, siteBit, base, pairBit, getElem?_replicate]
  apply parity.empty
  intro i hi
  simp [hi]

end UTMs.Binary14.Access

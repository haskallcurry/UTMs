module

public import UTMs.Binary14.Access.Sum

/-!
# Counting a run of selected positions in logarithmic time

For i in a finite interval, simultaneously impose two bit masks on i
and d+i. Pair consecutive terms and discard one low bit at a time.
Only a one-bit carry passes from one position to the next.
-/

@[expose] public section

namespace UTMs.Binary14.Access

@[inline] def clear (i mask : ℕ) := (i &&& mask) == 0

theorem clear_complement {i x d : ℕ} (hi : i < 2^d) (hx : x < 2^d) :
    clear (2^d-1-i) x = covers i x := by
  have he : 2^d-1-i = (2^d-1) ^^^ i := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [show 2^d-1-i = 2^d-(i+1) by omega, Nat.testBit_two_pow_sub_succ hi,
      Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    by_cases h : k < d
    · simp [h]
    · have h₀ := Nat.testBit_lt_two_pow (lt_of_lt_of_le hi
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : d ≤ k)))
      simp [h,h₀]
  apply Bool.eq_iff_iff.mpr
  rw [clear, he, Nat.and_xor_distrib_right, Nat.and_comm (2^d-1),
    Nat.and_two_pow_sub_one_of_lt_two_pow hx, covers, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    simpa [← Nat.xor_assoc] using congrArg (fun u => x ^^^ u) h
  · intro h
    rw [h, Nat.xor_self]

namespace Carry

theorem halves (i x : ℕ) :
    clear i x = (clear (i%2) (x%2) && clear (i/2) (x/2)) := by
  have h : (i &&& x)%2 = i%2 &&& x%2 := Nat.and_mod_two_pow (n := 1)
  apply Bool.eq_iff_iff.mpr
  simp only [clear, Bool.and_eq_true, beq_iff_eq, ← Nat.and_div_two, ← h]
  omega

@[inline] def pair (d x y : ℕ) (a b : Bool) : Bool × Bool :=
  if d%2 = 0 then
    if x%2 = 0 then
      if y%2 = 0 then (b,b) else (a ^^ b,false)
    else if y%2 = 0 then (a,b) else (a,false)
  else
    if x%2 = 0 then
      if y%2 = 0 then (a,a) else (a,b)
    else if y%2 = 0 then (false,a ^^ b) else (false,b)

@[inline] def term (d x y : ℕ) (a b : Bool) (i : ℕ) :=
  clear i y && ((a && clear (d+i) x) ^^ (b && clear (d+i+1) x))

theorem pair_term (d x y : ℕ) (a b : Bool) (i : ℕ) :
    (term d x y a b (i*2) ^^ term d x y a b (i*2+1)) =
      term (d/2) (x/2) (y/2) (pair d x y a b).1 (pair d x y a b).2 i := by
  have ho : d+(i*2+1) = d+i*2+1 := by omega
  rw [term, term, ho, halves (i*2), halves (i*2+1), halves (d+i*2),
    halves (d+i*2+1), halves (d+i*2+1+1), term, pair]
  rw [show i*2%2 = 0 by omega, show i*2/2=i by omega,
    show (i*2+1)%2=1 by omega, show (i*2+1)/2=i by omega,
    show (d+i*2)%2=d%2 by omega, show (d+i*2)/2=d/2+i by omega,
    show (d+i*2+1)%2=1-d%2 by omega, show (d+i*2+1)/2=d/2+i+d%2 by omega,
    show (d+i*2+1+1)%2=d%2 by omega, show (d+i*2+1+1)/2=d/2+i+1 by omega]
  have two (u : ℕ) : u%2 = 0 ∨ u%2 = 1 := by omega
  rcases two d with hd|hd <;> rcases two x with hx|hx <;> rcases two y with hy|hy <;>
    rw [hd, hx, hy] <;>
    cases a <;> cases b <;> cases clear i (y/2) <;> cases clear (d/2+i) (x/2) <;>
    cases clear (d/2+i+1) (x/2) <;> rfl

def loop (m d x y : ℕ) (a b : Bool) : Bool :=
  if m = 0 ∨ (a = false ∧ b = false) then false
  else
    let ab := pair d x y a b
    (decide (m%2 = 1) && term d x y a b (m-1)) ^^
      loop (m/2) (d/2) (x/2) (y/2) ab.1 ab.2
termination_by m

theorem loop_eq (m d x y : ℕ) (a b : Bool) :
    loop m d x y a b = parity m (term d x y a b) := by
  induction m using Nat.strong_induction_on generalizing d x y a b with
  | ind m ih =>
    rw [loop]
    split
    · rename_i h
      rcases h with rfl|⟨rfl,rfl⟩
      · rfl
      · symm; apply parity.empty; intro i _; simp [term]
    · rename_i h
      dsimp only
      rw [ih (m/2) (by omega), Bool.xor_comm]
      have hp : parity (m/2*2) (term d x y a b) =
          parity (m/2) (term (d/2) (x/2) (y/2) (pair d x y a b).1 (pair d x y a b).2) := by
        rw [parity.group]
        apply parity.congr
        intro i _
        simpa [parity] using pair_term d x y a b i
      rw [← hp]
      by_cases hm : m%2=1
      · rw [decide_eq_true hm, Bool.true_and, show m/2*2=m-1 by omega, ← parity.succ,
          Nat.sub_add_cancel (by omega : 1 ≤ m)]
      · rw [decide_eq_false hm, Bool.false_and, Bool.xor_false, show m/2*2=m by omega]

end Carry

def count (m d x y : ℕ) := Carry.loop m d x y true false

theorem count_eq (m d x y : ℕ) :
    count m d x y = parity m (fun i => clear i y && clear (d+i) x) := by
  rw [count, Carry.loop_eq]
  apply parity.congr
  intro i _
  simp [Carry.term]

end UTMs.Binary14.Access

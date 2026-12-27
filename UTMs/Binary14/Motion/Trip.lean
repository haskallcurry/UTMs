module

public import UTMs.Binary14.Motion.Stats

/-!
# An additive timing formula

A successful segment starts with a program of length P+t and a gap
of g+2 ones, consumes d bits, and writes a string with statistics a.
The cost includes a credit of two moves per zero remaining in the
queue, and charges the same credit for the initial zeros. These terms
cancel at intermediate cuts.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open List

/-- Count both program scans and queue operations. -/
def cost (P t g n d : ℕ) (a : Stats) :=
  let e := d+a.ones
  e*(4*(P+t)+7+2*e)+2*a.ones +
  a.ones*(2*(g+2+n)+8+a.ones)+a.twice +
  d*(2*(g+2)+2+d)

theorem cost_add (P t g n m d e : ℕ) (a b : Stats)
    (h : m+d = n+a.size) :
    cost P t g n d a + cost P (t+(d+a.ones)) (g+d) m e b =
      cost P t g n (d+e) (a ++ b) := by
  rw [Stats.size] at h
  have hh := congrArg (fun v => b.ones*v) h
  simp only [cost, Stats.app_ones, Stats.app_twice]
  grind

/-- Exact execution together with the balance of input and output lengths. -/
structure Trip (P t g d : ℕ) (a : Stats) (u w : Bits) (x y : Config) : Prop where
  balance : w.length+d = u.length+a.size
  counted : ∃ k, Counted k (d+a.ones) x y ∧ k+2*w.count false = cost P t g u.length d a + 2*u.count false

namespace Trip

variable {P t g d e : ℕ} {a b : Stats} {u w v : Bits} {x y z : Config}

theorem time (h : Trip P t g d a u w x y) :
    ∃ k, Moves k x y ∧ k+2*w.count false = cost P t g u.length d a + 2*u.count false := by
  obtain ⟨k,hk,he⟩ := h.counted
  exact ⟨k,hk.moves,he⟩

theorem refl : Trip P t g 0 Stats.nil u u x x :=
  ⟨rfl, 0, .refl, by simp [cost,Stats.nil]⟩

theorem trans (h : Trip P t g d a u w x y)
    (i : Trip P (t+(d+a.ones)) (g+d) e b w v y z) :
    Trip P t g (d+e) (a ++ b) u v x z := by
  obtain ⟨h₁,k,hk,h₂⟩ := h
  obtain ⟨i₁,j,hj,i₂⟩ := i
  constructor
  · rw [Stats.app_size]; omega
  · have hh := hk.trans hj
    rw [show d+a.ones+(e+b.ones) = d+e+(a ++ b).ones by rw [Stats.app_ones]; omega] at hh
    refine ⟨_, hh, ?_⟩
    rw [← cost_add _ _ _ _ _ _ _ _ _ h₁]
    omega

end Trip

theorem push_trip {b : Bool} {xs p : Bits} {d : ℕ}
    (hp : p.length+1 = 2^d) (hw : Valid (b :: xs)) (t g : ℕ) :
    Trip (2^d) t g 0 (Stats.ofBits (unit b)) (b :: xs) (b :: (xs ++ unit b))
      (ready d t g (false :: p) (b :: xs)) (ready d (t+1) g (p ++ [false]) (b :: (xs ++ unit b))) := by
  have h₁ := Clocked.issue d t g false p (b :: xs) hp
  have h₂ := Clocked.push hw (g+1) (store d (t+1) (p ++ [false]))
  have h₃ := Clocked.retreat d t g false p (b :: (xs ++ unit b)) hp
  constructor
  · rw [length_cons, length_append, length_cons, Stats.ofBits_size]; omega
  · rw [show 0+(Stats.ofBits (unit b)).ones = 1 by cases b <;> rfl]
    refine ⟨_, (h₁.trans h₂).trans h₃, ?_⟩
    have hu : Stats.ofBits (unit b) = ⟨b.toNat, 1, 2*b.toNat⟩ := by cases b <;> rfl
    have hz : (unit b).count false = b.toNat := by cases b <;> rfl
    simp only [cost, hu, count_cons, count_append, hz, Bool.not_false, Bool.toNat_true,
      Nat.zero_add, Nat.one_mul, Nat.zero_mul]
    omega

theorem pop_trip {b : Bool} {xs p : Bits} {d : ℕ}
    (hp : p.length+1 = 2^d) (hw : Valid (b :: xs)) (t g : ℕ) :
    Trip (2^d) t g 1 Stats.nil (b :: xs) xs
      (ready d t g (true :: p) (b :: xs)) (ready d (t+1) (g+1) (p ++ [true]) xs) := by
  have h₁ := Clocked.issue d t g true p (b :: xs) hp
  have h₂ := Clocked.pop hw (g+2) (store d (t+1) (p ++ [true]))
  have h₃ := Clocked.retreat d t (g+1) true p xs hp
  constructor
  · rfl
  · refine ⟨_, (h₁.trans h₂).trans h₃, ?_⟩
    cases b <;> simp [cost, Stats.nil] <;> omega

end UTMs.Binary14.Motion

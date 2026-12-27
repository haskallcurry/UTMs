module

public import UTMs.Binary14.Result.Sweeps

/-!
# Printing directly with the fourteen-state machine

Each logical bit b occupies the physical pair [b, 1]. Its first cell
lets us choose between two lengths. Its second cell always prints zeros
in the logical alphabet. We keep track of the number of A commands as
we compose programs. There is one D command per physical input cell.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List

abbrev Bits := List Bool

def pair (b : Bool) : Bits := [b, true]
def physical (w : Bits) := w.flatMap pair

@[simp] theorem physical_append (u v : Bits) :
    physical (u ++ v) = physical u ++ physical v := flatMap_append

@[simp] theorem physical_length (w : Bits) : (physical w).length = 2*w.length := by
  exact Counter.uniform_length (f := pair) (fun _ => rfl) _

theorem physical_valid (w : Bits) : Valid (physical w) := by
  induction w with
  | nil => exact .nil
  | cons b w h =>
    cases b
    · exact .pair h
    · exact .one (.one h)

theorem physical_zeros (n : ℕ) : physical (replicate n false) = copies n (unit true) := by
  rw [physical, flatMap_replicate]; rfl

theorem physical_ones (n : ℕ) : physical (replicate n true) = copies (2*n) (unit false) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [replicate_succ, physical, flatMap_cons, ← physical, ih,
      show 2*(n+1) = 2 + 2*n by omega, copies_add]
    rfl

/-- A slice with a prescribed starting position. -/
def At (w : Bits) (i : ℕ) (v : Bits) :=
  ∃ l r, w = l ++ v ++ r ∧ l.length = i

namespace At

variable {w v u : Bits} {i j : ℕ}

theorem middle (l v r : Bits) : At (l ++ v ++ r) l.length v := ⟨_, _, rfl, rfl⟩

theorem refl (w : Bits) : At w 0 w := ⟨[], [], by simp, rfl⟩

theorem left (u : Bits) (h : At w i v) : At (u ++ w) (u.length+i) v := by
  obtain ⟨l, r, rfl, rfl⟩ := h
  exact ⟨u ++ l, r, by simp only [append_assoc], length_append⟩

theorem right (h : At w i v) (u : Bits) : At (w ++ u) i v := by
  obtain ⟨l, r, rfl, rfl⟩ := h
  exact ⟨l, r ++ u, by simp only [append_assoc], rfl⟩

theorem trans (h : At w i v) (k : At v j u) : At w (i+j) u := by
  obtain ⟨l, r, rfl, rfl⟩ := h
  exact (k.left l).right r

theorem suffix (h : At w i v) (k : ℕ) (hk : k ≤ i) : At (w.drop k) (i-k) v := by
  obtain ⟨l, r, rfl, rfl⟩ := h
  rw [append_assoc, drop_append_of_le_length hk]
  exact ⟨l.drop k, r, by rw [append_assoc], length_drop⟩

theorem take (h : At w i v) (k : ℕ) (hk : i+v.length ≤ k) : At (w.take k) i v := by
  obtain ⟨l, r, rfl, rfl⟩ := h
  rw [take_append, take_of_length_le (by rw [length_append]; exact hk)]
  exact ⟨l, _, rfl, rfl⟩

end At

/-- The extra cost is the number of append commands. -/
structure Build (p u v : Bits) (a : ℕ) : Prop where
  chunk : Chunk p (physical u) (physical v)
  cost : p.length = 2*u.length + a

namespace Build

variable {p u v q w z : Bits} {a b : ℕ}

theorem nil : Build [] [] [] 0 := ⟨.nil, rfl⟩

theorem append (h : Build p u v a) (k : Build q w z b) :
    Build (p ++ q) (u ++ w) (v ++ z) (a+b) := by
  constructor
  · rw [physical_append, physical_append]; exact h.chunk.append k.chunk
  · rw [length_append, length_append, h.cost, k.cost]; omega

theorem many {α : Type} (xs : List α) (f g k : α → Bits) (a : ℕ)
    (h : ∀ i ∈ xs, Build (f i) (g i) (k i) a) :
    Build (xs.flatMap f) (xs.flatMap g) (xs.flatMap k) (a*xs.length) := by
  induction xs with
  | nil => rw [length_nil, Nat.mul_zero]; exact .nil
  | cons x xs ih =>
    rw [flatMap_cons, flatMap_cons, flatMap_cons, length_cons, Nat.mul_succ, Nat.add_comm]
    exact (h x mem_cons_self).append (ih (fun y hy => h y (mem_cons_of_mem _ hy)))

end Build

def idle (n : ℕ) := replicate (2*n) true

theorem skip (w : Bits) : Build (idle w.length) w [] 0 := by
  induction w with
  | nil => exact .nil
  | cons b w ih =>
    rw [length_cons, idle, show 2*(w.length+1) = 2*w.length+1+1 by omega,
      replicate_succ, replicate_succ]
    exact ⟨Chunk.cons 0 b (.cons 0 true ih.chunk), by simp; omega⟩

theorem Build.pad {p u v : Bits} {a i n : ℕ} (h : Build p u v a)
    (w : Bits) (hw : At w i u) (hl : w.length = n) :
    Build (idle i ++ p ++ idle (n-i-u.length)) w v a := by
  obtain ⟨l, r, rfl, rfl⟩ := hw
  rw [length_append, length_append] at hl
  have t := ((skip l).append h).append (skip r)
  rwa [nil_append, append_nil, Nat.zero_add, Nat.add_zero,
    show r.length = n-l.length-u.length by omega] at t

/-- First cell of a pair. The longer branch is selected by a one. -/
def pulse (w : ℕ) (b : Bool) := if b then replicate (2*w) false else replicate w true

theorem pulse_length (w : ℕ) (b : Bool) : (pulse w b).length = w + b.toNat*w := by
  cases b <;> simp [pulse]; omega

theorem pulse_print (w : ℕ) (b : Bool) :
    Chunk (cmds (2*w)) [b] (physical (pulse w b)) := by
  cases b
  · rw [show pulse w false = replicate w true from rfl, physical_ones]
    exact .single _ _
  · rw [show pulse w true = replicate (2*w) false from rfl, physical_zeros]
    exact .single _ _

/-- Use a pair to print a pulse and then a fixed number of zeros. -/
theorem print_pair (w n : ℕ) (b : Bool) :
    Build (cmds (2*w) ++ cmds n) [b] (pulse w b ++ replicate n false) (2*w+n) := by
  constructor
  · rw [physical_append, physical_zeros]
    exact (pulse_print w b).append (Chunk.single n true)
  · simp [cmds]; omega

end UTMs.Binary14.Compact

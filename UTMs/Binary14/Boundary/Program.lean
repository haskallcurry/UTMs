module

public import UTMs.Binary14.Boundary.Path
public import UTMs.Binary14.Program

/-!
# The complete path through the program

A sweep begins when L first reaches the blank left of the program.
Some turns add two neutral pairs. The finite tape representation can
also retain zero, one or two explicit blanks beyond those pairs.
-/

@[expose] public section

namespace UTMs.Binary14.Boundary

open List State StateTransition Grill13

def blanks : Mode → Bits
  | some (.tip .rv1 _) | some (.tip .rx1 _) => []
  | some (.tip .rv0 _) | some (.tip .rx0 _) => [false, false]
  | _ => [false]

def margin (p : Mode) : ℕ → Bits
  | 0 => [false]
  | _+1 => blanks p

def strip (p : Mode) (s : ℕ) (u : Bits) := replicate (s * rise p) false ++ u

def deck (p : Mode) (s : ℕ) (u : Bits) :=
  false :: ((pairs (strip p s u)).reverse ++ margin p s)

def beginAt (p : Mode) (s : ℕ) (u r : Bits) :=
  back L (margin p s) (pairs (strip p s u) ++ false :: r)

variable (p : Mode) (i : ℕ)

theorem readPairs {u v : Bits} {b : Bool} (h : Scan u v b) (l r : Bits) :
    Path p (2*u.length) (fwd U l (pairs u ++ r), i)
      (fwd (carry b) ((pairs v).reverse ++ l) r, i) := by
  induction h generalizing r with
  | nil => exact .refl
  | @snoc u v b _ c ih =>
    rw [pairs_append, pairs_append, append_assoc, reverse_append, append_assoc,
      length_append, length_singleton, Nat.mul_succ]
    refine (ih _).trans ?_
    cases b <;> cases c <;> exact .head rfl (.single rfl)

theorem rewindPairs (u l r : Bits) :
    Path p (2*u.length) (back L ((pairs u).reverse ++ l) r, i)
      (back L l (pairs u ++ r), i) := by
  induction u generalizing l with
  | nil => exact .refl
  | cons b u ih =>
    rw [show pairs (b :: u) = [true, b] ++ pairs u from rfl, reverse_append,
      append_assoc, append_assoc, length_cons, Nat.mul_succ]
    refine (ih _).trans ?_
    cases b <;> exact .head rfl (.single rfl)

/-- Cross two consecutive zeros with a one on either side. -/
theorem crossing (l r : Bits) :
    Path p (5+2*extra p) (back L (false :: false :: true :: l) (true :: r), i)
      (back L l (true :: false :: false :: true :: r), i) := by
  match p with
  | none | some (.past _) | some (.tip _ true) | some (.tip _ false) => rfl

theorem rewind {u v : Bits} {b : Bool} (h : Scan u v b) (hu : u ≠ []) (l r : Bits) :
    Path p (2*u.length+1+(2+2*extra p)*(!b).toNat)
      (back L (false :: ((pairs v).reverse ++ l)) (true :: r), i)
      (back L l (pairs v ++ false :: true :: r), i) := by
  cases h with
  | nil => contradiction
  | @snoc u v c h b =>
    have he : u.length = v.length := by
      induction h with
      | nil => rfl
      | snoc _ _ ih => simp [ih]
    rw [length_append, length_singleton, he, pairs_append, reverse_append, append_assoc, append_assoc]
    cases b
    · rw [show 2*(v.length+1)+1+(2+2*extra p)*(!false).toNat = (5+2*extra p)+2*v.length by
        simp; omega]
      exact (crossing p i _ _).trans (rewindPairs p i v l _)
    · rw [show 2*(v.length+1)+1+(2+2*extra p)*(!true).toNat = 3+2*v.length by simp; omega]
      exact Path.trans (.head rfl (.head rfl (.single rfl))) (rewindPairs p i v l _)

/-- All cases are exact short runs. In the last case the reader
briefly visits the first guard of the program twice. -/
theorem reflect (s : ℕ) (r : Bits) :
    Path p (5+turnDelay p) (back L (margin p s) (true :: r), i)
      (fwd U ((pairs (replicate (rise p) false)).reverse ++ margin p (s+1)) (true :: r), i) := by
  match p with
  | none | some (.past false) | some (.past true) => cases s <;> rfl
  | some (.tip t _) => cases t <;> cases s <;> rfl

theorem commandRun {u v : Bits} {b : Bool} (h : Scan u v b) (hu : u ≠ [])
    (s : ℕ) (r : Bits) :
    Path p (5+turnDelay p+2*(s*rise p+u.length)+1) (beginAt p s u r, i)
      (fwd (command b) (deck p (s+1) v) r, i) := by
  have hn : strip p s u ≠ [] := by simp [strip,hu]
  have ht : Path p (5+turnDelay p) (beginAt p s u r,i)
      (fwd U ((pairs (replicate (rise p) false)).reverse ++ margin p (s+1))
        (pairs (strip p s u) ++ false :: r), i) := by
    obtain ⟨a,as,he⟩ := exists_cons_of_ne_nil hn
    rw [beginAt, he]
    exact reflect p i s _
  have hr := readPairs p i (scan_zeros h (s*rise p))
    ((pairs (replicate (rise p) false)).reverse ++ margin p (s+1)) (false :: r)
  rw [length_append,length_replicate] at hr
  refine (ht.trans hr).tail ?_
  have hs : strip p (s+1) v = replicate (rise p) false ++ (replicate (s*rise p) false ++ v) := by
    rw [strip, Nat.succ_mul, Nat.add_comm (s*rise p), replicate_add, append_assoc]
  rw [deck, hs, pairs_append (replicate (rise p) false), reverse_append, append_assoc]
  cases b <;> rfl

end UTMs.Binary14.Boundary

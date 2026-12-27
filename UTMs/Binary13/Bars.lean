module

public import UTMs.Binary13.Plan

/-!
# Sending one bit from each record

A record contains a train and any spare packets already produced
by wraps. Its length is unbounded, but the next signal always uses
exactly the original train.
-/

@[expose] public section

namespace UTMs.Binary13.Plan

open List

variable {σ α : Type} {P : Plan σ α}

def train (n : ℕ) (u : Bool) : Line σ α :=
  replicate n (if u then .grow else plain .blank)

def spare (k : ℕ) : Line σ α := replicate k (plain .pad)

def bar (n k : ℕ) (l : Tile σ α) (u : Bool) (r : Tile σ α) : Line σ α :=
  l :: (train n u ++ spare k ++ [r])

def idle (n k : ℕ) (p : Phase σ α) (l r : Role α) : Line σ α :=
  bar n k (put p l) false (put p r)

def live (n k : ℕ) (p : Phase σ α) (l r : Role α) (u : Bool) : Line σ α :=
  bar n k (beginAt (pulse u) p l) false (endAt (pulse u) p r)

def ready (n k : ℕ) (p : Phase σ α) (l r : Role α) (u : Bool) : Line σ α :=
  bar n k (put p l) u (put p r)

def Cross (D : P.Hardware) (b : Bool) (xs : Line σ α) (c : Bool) (ys : Line σ α) :=
  Across D b none xs c none ys

variable (D : P.Hardware)

theorem Cross.append {D : P.Hardware} {b c a : Bool} {xs ys us vs : Line σ α}
    (h : Cross D b xs c ys) (g : Cross D c us a vs) :
    Cross D b (xs ++ us) a (ys ++ vs) := Across.append h g

theorem point (b : Bool) (p : Phase σ α) (l : Role α) :
    Cross D b [put p l] b [P.control p l b] :=
  Across.normal (mark p l) b none

theorem blanks (b : Bool) (n : ℕ) :
    Cross D b (train n false) b (train n false) := Across.many D b none .blank n

theorem pads (b : Bool) (k : ℕ) :
    Cross D b (spare k) b (spare k) := Across.many D b none .pad k

theorem rigid (b : Bool) (n k : ℕ) (p : Phase σ α) (l r : Role α) :
    Cross D b (idle n k p l r) b (bar n k (P.control p l b) false (P.control p r b)) :=
  (point D b p l).append (((blanks D b n).append (pads D b k)).append (point D b p r))

theorem charged (b u : Bool) (n k : ℕ) (p : Phase σ α) (l r : Role α) :
    Cross D b (live n k p l r u) b (bar n k (P.control p l b) u (P.control p r b)) := by
  have ht : Across D b (pulse u) (train n false) b (pulse u) (train n u) := by
    cases u <;> exact Across.many D b _ .blank n
  have hp : Across D b (pulse u) (spare k) b (pulse u) (spare k) := by
    cases u <;> exact Across.many D b _ .pad k
  exact Across.append (Across.shift (mark p l) b none (pulse u))
    ((ht.append hp).append (Across.shift (mark p r) b (pulse u) none))

theorem flip (b u : Bool) (k : ℕ) :
    Cross D b (train D.r u ++ spare k) (b ^^ u)
      (train D.r false ++ spare ((b && u).toNat + k)) := by
  cases b <;> cases u
  · rw [show (false && false).toNat = 0 from rfl,zero_add]
    exact (blanks D _ _).append (pads D _ _)
  · rw [show (false && true).toNat = 0 from rfl,zero_add]
    exact Across.append .half (pads D true k)
  · rw [show (true && false).toNat = 0 from rfl,zero_add]
    exact (blanks D _ _).append (pads D _ _)
  · rw [show (true && true).toNat = 1 from rfl,spare,spare,replicate_add 1,← append_assoc]
    exact Across.append .wrap (pads D false k)

theorem carry (b u : Bool) (k : ℕ) (p : Phase σ α) (l r : Role α) :
    Cross D b (ready D.r k p l r u) (b ^^ u)
      (bar D.r ((b && u).toNat+k) (P.control p l b) false (P.control p r (b ^^ u))) :=
  (point D b p l).append ((flip D b u k).append (point D _ p r))

end UTMs.Binary13.Plan

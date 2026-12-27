module

public import UTMs.Grill.Emit

/-!
# Genera Tag with two children

A generation is read left to right. Each symbol chooses two children using
the incoming phase, then toggles the phase if its width bit is set. The
ending phase carries over to the next generation. A designated stop symbol
is used only in the final generation of the binary machine compiler.
-/

@[expose] public section

namespace UTMs.Genera

open List

/-- An explicit finite alphabet makes the compiler executable. -/
structure Grammar (α : Type) where
  letters : List α
  covers : ∀ y, y ∈ letters
  stop : α
  width : α → Bool
  children : Bool → α → α × α

variable {α : Type}

def advance (G : Grammar α) : Bool → List α → Bool
  | p, [] => p
  | p, y :: ys => advance G (p ^^ G.width y) ys

def pairs (G : Grammar α) : Bool → List α → List (α × α)
  | _, [] => []
  | p, y :: ys => G.children p y :: pairs G (p ^^ G.width y) ys

def flattenPairs (ps : List (α × α)) : List α := ps.flatMap fun (f, g) => [f, g]

def next (G : Grammar α) (p : Bool) (ys : List α) := flattenPairs (pairs G p ys)

theorem advance_append (G : Grammar α) (p : Bool) (xs ys : List α) :
    advance G p (xs ++ ys) = advance G (advance G p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem next_cons (G : Grammar α) (p : Bool) (y : α) (ys : List α) :
    next G p (y :: ys) = (G.children p y).1 :: (G.children p y).2 ::
      next G (p ^^ G.width y) ys := rfl

theorem next_append (G : Grammar α) (p : Bool) (xs ys : List α) :
    next G p (xs ++ ys) = next G p xs ++ next G (advance G p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons y xs ih => simp only [cons_append, next_cons, ih, advance]

end UTMs.Genera

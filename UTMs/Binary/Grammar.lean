module

public import UTMs.Binary.Basic
public import UTMs.Genera.Basic

/-!
# Three Genera Tag generations per binary step

Each non-padding word is a header, two unary stacks and a trailer. The
first generation pushes and pops, the second broadcasts the popped bit,
and the third resets the phase. Pair padding never changes phase.
-/

@[expose] public section

namespace UTMs.Binary

open List Genera

inductive Kind | header | L | R | trailer
  deriving DecidableEq, Repr

inductive Letter (Q : Type)
  | main (state : Q) (read : Bool) (kind : Kind)
  | broadcast (state : Q) (kind : Kind)
  | reset (state : Q) (read : Bool) (kind : Kind)
  | dummy
  | stop
  deriving DecidableEq, Repr

open Kind Letter

variable {Q : Type} (M : Machine Q)

/-- The control is the pair of current state and scanned bit. -/
def alphabet : List (Letter Q) :=
  dummy :: stop :: M.states.flatMap fun q =>
    [header, L, R, trailer].flatMap fun k =>
      [main q false k, main q true k, broadcast q k, reset q false k, reset q true k]

theorem alphabet_complete (y : Letter Q) : y ∈ alphabet M := by
  cases y with
  | main q b k | reset q b k =>
    have := M.covers q
    cases b <;> cases k <;> simp [alphabet, this]
  | broadcast q k =>
    have := M.covers q
    cases k <;> simp [alphabet, this]
  | dummy | stop => simp [alphabet]

/-- Only cells of the stack being popped have width one. -/
def popSide : Dir → Kind → Bool
  | .left, L | .right, R => true
  | _, _ => false

def width : Letter Q → Bool
  | main q b k => (M.table q b).elim false (fun a => popSide a.move k)
  | reset _ b trailer => b
  | _ => false

/-- Push by doubling every cell of one stack and inserting the written
bit next to its end marker. Pop by keeping every second cell of the other. -/
def update (a : Action Q) (p : Bool) (k : Kind) : List (Letter Q) :=
  let tag := broadcast a.next
  match k with
  | header => [tag header] ++ if a.move == .right && a.write then [tag L] else []
  | trailer => (if a.move == .left && a.write then [tag R] else []) ++ [tag trailer]
  | L | R => if popSide a.move k then (if p then [tag k] else []) else [tag k, tag k]

/-- The non-padding part of each production. Only the header may emit a stop. -/
def output (p : Bool) : Letter Q → List (Letter Q)
  | main q b k => (M.table q b).elim [] (fun a => update a p k)
  | broadcast q k =>
    match M.table q p with
    | none => if k == header then [stop] else []
    | some _ => [reset q p k]
  | reset q b k => [main q b k]
  | dummy | stop => []

def children (p : Bool) (y : Letter Q) : Letter Q × Letter Q :=
  let ys := output M p y
  (ys.headD dummy, ys[1]?.getD dummy)

def grammar : Grammar (Letter Q) where
  letters := alphabet M
  covers := alphabet_complete M
  stop := stop
  width := width M
  children := children M

def real : Letter Q → Bool
  | dummy => false
  | _ => true

def clean (xs : List (Letter Q)) := xs.filter real

/-- Calculate just the meaningful children of a word. -/
def expand : Bool → List (Letter Q) → List (Letter Q)
  | _, [] => []
  | p, y :: ys => output M p y ++ expand (p ^^ width M y) ys

theorem expand_append (p : Bool) (xs ys : List (Letter Q)) :
    expand M p (xs ++ ys) =
      expand M p xs ++ expand M (advance (grammar M) p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons y xs ih => simp only [cons_append, expand, advance, ih, append_assoc]; rfl

theorem children_clean (p : Bool) (y : Letter Q) :
    clean [(children M p y).1, (children M p y).2] = output M p y := by
  cases y with
  | main q b k =>
    unfold children
    simp only [output]
    cases M.table q b with
    | none => rfl
    | some a =>
      obtain ⟨w, d, q'⟩ := a
      cases d <;> cases k <;> cases p <;> cases w <;> rfl
  | broadcast q k =>
    unfold children
    simp only [output]
    cases M.table q p <;> cases k <;> rfl
  | reset | dummy | stop => rfl

theorem clean_append (xs ys : List (Letter Q)) :
    clean (xs ++ ys) = clean xs ++ clean ys := filter_append _ _

theorem clean_cons (y : Letter Q) (ys : List (Letter Q)) :
    clean (y :: ys) = if real y then y :: clean ys else clean ys := filter_cons

theorem not_real {y : Letter Q} (h : real y ≠ true) : y = dummy := by
  cases y <;> first | rfl | exact absurd rfl h

theorem advance_clean (p : Bool) (xs : List (Letter Q)) :
    advance (grammar M) p xs = advance (grammar M) p (clean xs) := by
  induction xs generalizing p with
  | nil => rfl
  | cons y ys ih =>
    rw [clean_cons, advance]
    split
    · exact ih _
    · rename_i h
      rw [not_real h]
      change advance _ (p ^^ false) _ = _
      rw [Bool.xor_false, ih]

theorem next_clean (p : Bool) (xs : List (Letter Q)) :
    clean (next (grammar M) p xs) = expand M p (clean xs) := by
  induction xs generalizing p with
  | nil => rfl
  | cons y ys ih =>
    change clean ([(children M p y).1, (children M p y).2] ++
      next (grammar M) (p ^^ width M y) ys) = _
    rw [clean_append, children_clean, ih, clean_cons]
    split
    · rfl
    · rename_i h
      rw [not_real h, show width M dummy = false from rfl, Bool.xor_false]
      rfl

end UTMs.Binary

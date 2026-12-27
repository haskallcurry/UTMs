module

public import UTMs.Grill13.Program
public import UTMs.Grill.Basic

/-!
# Queue sweeps

At the fixed cut, a command enters the queue in one of the two states and
returns to the program in state 0. The left half, including any pending
program cell, stays untouched. Restoring a run of `>` cells is common to
all these sweeps.
-/

@[expose] public section

namespace UTMs.Grill13

open Sym List StateTransition

def idleBit (b : Bool) : Sym := if b then I else i
def activeBit (b : Bool) : Sym := if b then X else x

def idle (bs : List Bool) := bs.map idleBit ++ [e]
def active (bs : List Bool) := bs.map activeBit ++ [o]
def pad (n : ℕ) (r : List Sym) := replicate n gt ++ r

/-- At the start of a run there is at least one filler cell. -/
def ready (n : ℕ) (bs : List Bool) := pad (n+1) (idle bs)
def busy (n : ℕ) (bs : List Bool) := pad (n+1) (active bs)
def blocked (n m : ℕ) (bs : List Bool) := pad n (replicate m lt ++ idle bs)

theorem pad_succ (n : ℕ) (r : List Sym) : pad (n+1) r = pad n (gt :: r) := by
  simp [pad, replicate_succ']

/-- The semantics of one complete response to a command from the program. -/
def Action (s : Bool) (r r' : List Sym) : Prop :=
  ∀ l, Reaches₁ step (send s l r) (request l r')

theorem Action.pad {s : Bool} {r r' : List Sym} (h : Action s r r') (n : ℕ) :
    Action s (pad n r) (pad n r') := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro l
    refine .head (b := send s (lt :: l) (Grill13.pad n r)) ?_ ((ih (lt :: l)).tail ?_)
    · cases s <;> rfl
    · rfl

theorem ready_empty (n : ℕ) (l : List Sym) : Halts step (send true l (ready n [])) := by
  suffices ∀ (k : ℕ) (u : List Sym), Halts step (send true u (pad k [e])) from this (n+1) l
  intro k
  induction k with
  | zero => intro u; exact halts_now rfl
  | succ k ih =>
    intro u
    exact halts_of_reaches (.single rfl) (ih (lt :: u))

theorem consume_zero (n : ℕ) (bs : List Bool) :
    Action true (ready n (false :: bs)) (blocked n 2 bs) := by
  rw [ready, pad_succ, blocked]
  apply Action.pad
  intro l
  exact .head rfl (.head rfl (.single rfl))

/-- The first sweep after consuming a one turns idle letters into active ones. -/
theorem activate (bs : List Bool) : Action false (idle bs) (active bs) := by
  induction bs with
  | nil => intro l; exact .single rfl
  | cons b bs ih =>
    intro l
    cases b
    · exact .head rfl ((ih (a :: l)).tail rfl)
    · exact .head rfl ((ih (A :: l)).tail rfl)

theorem consume_one (n : ℕ) (bs : List Bool) :
    Action true (ready n (true :: bs)) (busy (n+1) bs) := by
  rw [ready, busy, pad_succ (n+1)]
  apply Action.pad
  intro l
  exact .head rfl ((activate bs (lt :: l)).tail rfl)

/-- At the active end marker the state-1 sweep visits a fresh blank, extends
the queue by one, and puts the marker back on the new end. -/
theorem extend_active (bs : List Bool) :
    Action true (active bs) (active (bs.map (!·) ++ [true])) := by
  induction bs with
  | nil =>
    intro l
    exact .head rfl (.head rfl (.single rfl))
  | cons b bs ih =>
    intro l
    cases b
    · exact .head rfl ((ih (A :: l)).tail rfl)
    · exact .head rfl ((ih (a :: l)).tail rfl)

theorem extend_busy (n : ℕ) (bs : List Bool) :
    Action true (busy n bs) (busy n (bs.map (!·) ++ [true])) :=
  (extend_active bs).pad (n+1)

theorem close_active (bs : List Bool) (l : List Sym) :
    Reaches₁ step (send false l (active bs))
      ⟨true, Tape.atLeft q l (idle (bs.map (!·)))⟩ := by
  induction bs generalizing l with
  | nil => exact .single rfl
  | cons b bs ih =>
    cases b
    · exact .head rfl ((ih (A :: l)).tail rfl)
    · exact .head rfl ((ih (a :: l)).tail rfl)

theorem close_busy (n : ℕ) (bs : List Bool) :
    Action false (busy n bs) (blocked n 1 (bs.map (!·))) := by
  rw [busy, pad_succ, blocked]
  apply Action.pad
  intro l
  exact .head rfl ((close_active bs (lt :: l)).tail rfl)

theorem ignore_blocked (n m : ℕ) (bs : List Bool) :
    Action true (blocked n (m+1) bs) (blocked n (m+1) bs) := by
  apply Action.pad
  intro l
  exact .single rfl

theorem unblock (n m : ℕ) (bs : List Bool) :
    Action false (blocked n (m+1) bs) (blocked (n+1) m bs) := by
  rw [blocked, blocked, pad_succ]
  apply Action.pad
  intro l
  exact .single rfl

end UTMs.Grill13

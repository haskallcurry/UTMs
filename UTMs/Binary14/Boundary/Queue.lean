module

public import UTMs.Binary14.Boundary.Program
public import UTMs.Binary14.Queue
public import UTMs.Binary14.Result.Readout

/-!
# Queue actions for the new turns

Each sweep has exactly one D0 event, including an empty deletion.
The scanner for A also has a well-defined effect on the empty queue.
-/

@[expose] public section

namespace UTMs.Binary14.Boundary

open List State StateTransition

variable (p : Mode) (i : ℕ)

theorem tailRun {xs : Bits} (h : Valid xs) (b : Bool) (l : Bits) :
    Path p (2*xs.length+6+2*b.toNat) (fwd (scanner b) (true :: l) (xs ++ [false]), i)
      (back L l (true :: (xs ++ (unit b ++ [false]))), i+1) := by
  induction h generalizing l with
  | nil =>
    cases b <;> match p with
    | none | some (.past _) | some (.tip _ true) | some (.tip _ false) => rfl
  | @one xs h ih =>
    rw [length_cons, show 2*(xs.length+1)+6+2*b.toNat = 2*xs.length+6+2*b.toNat+1+1 by omega]
    refine .head ?_ ((ih (true :: l)).tail ?_)
    · cases b <;> rfl
    · rfl
  | @pair xs h ih =>
    rw [length_cons, length_cons,
      show 2*(xs.length+1+1)+6+2*b.toNat = 2*xs.length+6+2*b.toNat+1+1+1+1 by omega]
    have t := (ih (false :: true :: l)).trans
      (show Path p 2 _ (back L l (true :: false :: true :: (_ ++ (unit b ++ [false]))), i+1)
        from .head rfl (.single rfl))
    cases b <;> exact .head rfl (.head rfl t)

/-- The extra word is 1 on an empty queue, just as on a leading zero. -/
def add (xs : Bits) := xs ++ unit (xs.headD false)

theorem valid_add {xs : Bits} (h : Valid xs) : Valid (add xs) := h.append (valid_unit _)

/-- The return crosses a double zero at the queue marker exactly
when the push started with a zero. -/
def atZero : Bits → ℕ
  | false :: _ => 1
  | _ => 0

def pushTime (p : Mode) (g : ℕ) (xs : Bits) :=
  2*g + (if xs.isEmpty then 9 else 2*xs.length+11) + 2*extra p*atZero xs

theorem pushRun {xs : Bits} (h : Valid xs) (g : ℕ) (l : Bits) :
    Path p (pushTime p g xs) (fwd A l (queue (g+1) xs), i)
      (back L l (queue (g+1) (add xs)), i+1) := by
  induction g generalizing l with
  | succ g ih =>
    rw [queue_succ, queue_succ, show pushTime p (g+1) xs = pushTime p g xs+1+1 by
      rw [pushTime,pushTime]; omega]
    exact .head rfl ((ih (true :: l)).tail rfl)
  | zero =>
    cases h with
    | nil =>
      match p with
      | none | some (.past _) | some (.tip _ true) | some (.tip _ false) =>
        rfl
    | @one xs h =>
      simp only [add, headD_cons, queue, cons_append, append_assoc]
      rw [show pushTime p 0 (true :: xs) = 2*xs.length+6+2*true.toNat+2+3 by
        simp [pushTime,atZero]; omega]
      refine .head rfl (.head rfl (.head rfl ?_))
      exact (tailRun p i h true (false :: true :: l)).trans (.head rfl (.single rfl))
    | @pair xs h =>
      simp only [add, headD_cons, queue, cons_append, append_assoc]
      rw [show pushTime p 0 (false :: true :: xs) =
          2*xs.length+6+2*false.toNat+(5+2*extra p)+4 by simp [pushTime,atZero]; omega]
      refine .head rfl (.head rfl (.head rfl (.head rfl ?_)))
      exact (tailRun p i h false (false :: false :: true :: l)).trans (crossing _ _ _ _)

theorem popRun {b : Bool} {xs : Bits} (h : Valid (b :: xs)) (g : ℕ) (l : Bits) :
    Path p (2*g+3+2*(!b).toNat) (fwd D l (queue g (b :: xs)), i)
      (back L l (queue (g+1) xs), i+1) := by
  induction g generalizing l with
  | succ g ih =>
    rw [queue_succ, queue_succ (g+1), show 2*(g+1)+3+2*(!b).toNat =
      2*g+3+2*(!b).toNat+1+1 by omega]
    exact .head rfl ((ih (true :: l)).tail rfl)
  | zero =>
    cases h
    · match p with
      | none | some (.past _) | some (.tip _ true) | some (.tip _ false) =>
        rfl
    · match p with
      | none | some (.past _) | some (.tip _ _) => rfl

def mark : Mode → Bool
  | some (.tip .rx0 _) | some (.tip .rx1 _) => true
  | _ => false

def endAt (p : Mode) (l : Bits) : Config :=
  match p with
  | none => ⟨C,false :: true :: l,false,[]⟩
  | some (.past x) => ⟨C,x :: true :: true :: l,false,[]⟩
  | some (.tip _ _) => ⟨C,l,true,[mark p,true]⟩

/-- Count left from the scanned one on a tip machine, or from the
second cell to the left on the other machines. Remove any extra mark. -/
def read (p : Mode) (t : Tape Bool) :=
  if stopBit p then (t.left.takeWhile id).length + 1
  else Result.gap t - extra p

theorem done (l : Bits) : (tm p).step (endAt p l) = none := by
  rw [halt]
  match p with
  | none | some (.past _) | some (.tip _ _) => exact ⟨rfl,rfl⟩

theorem read_end (g : ℕ) (l : Bits) :
    read p (endAt p (replicate g true ++ false :: l)).tape = g+1 := by
  match p with
  | none | some (.past _) | some (.tip _ _) =>
    simp [read, stopBit, endAt, Result.gap, extra, takeWhile_cons_of_pos]

theorem emptyRun (g : ℕ) (l : Bits) :
    Path p (g+2+haltDelay p) (fwd D l (queue g []), i)
      (endAt p (replicate g true ++ l), i+1) := by
  induction g generalizing l with
  | zero =>
    match p with
    | none => rfl
    | some (.past _) => rfl
    | some (.tip t _) => cases t <;> rfl
  | succ g ih =>
    rw [queue_succ, replicate_succ' (n := g), append_assoc,
      show g+1+2+haltDelay p = g+2+haltDelay p+1 by omega]
    exact .head rfl (ih (true :: l))

end UTMs.Binary14.Boundary

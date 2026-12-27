module

public import UTMs.Binary14.Program

/-!
# Queue sweeps

One explicit blank follows the data. A nonempty suffix consists of a 1
or a 01 followed by another valid suffix. The two scans pass the same
suffix but enter the blank region one cell apart.
-/

@[expose] public section

namespace UTMs.Binary14

open State List StateTransition

inductive Valid : List Bool → Prop
  | nil : Valid []
  | one {xs} : Valid xs → Valid (true :: xs)
  | pair {xs} : Valid xs → Valid (false :: true :: xs)

theorem Valid.tail {b : Bool} {xs : List Bool} (h : Valid (b :: xs)) : Valid xs := by
  cases h with
  | one h => exact h
  | pair h => exact .one h

theorem Valid.append {xs ys : List Bool} (h : Valid xs) (g : Valid ys) : Valid (xs ++ ys) := by
  induction h with
  | nil => exact g
  | one _ ih => exact .one ih
  | pair _ ih => exact .pair ih

def unit (b : Bool) : List Bool := if b then [false, true] else [true]

theorem valid_unit (b : Bool) : Valid (unit b) := by
  cases b
  · exact .one .nil
  · exact .pair .nil

def scanner (b : Bool) : State := if b then A else I

theorem scan_tail {xs : List Bool} (h : Valid xs) (b : Bool) (l : List Bool) :
    Reaches step (fwd (scanner b) (true :: l) (xs ++ [false]))
      (back L l (true :: (xs ++ (unit b ++ [false])))) := by
  induction h generalizing l with
  | nil =>
    cases b
    · exact .head rfl (.head rfl (.head rfl (.head rfl (.head rfl (.single rfl)))))
    · exact .head rfl (.head rfl (.head rfl (.head rfl (.head rfl
        (.head rfl (.head rfl (.single rfl)))))))
  | one h ih =>
    refine .head ?_ ((ih (true :: l)).tail ?_)
    · cases b <;> rfl
    · rfl
  | pair h ih =>
    have t := (ih (false :: true :: l)).trans
      (show Reaches step _ (back L l (true :: false :: true :: (_ ++ (unit b ++ [false]))))
        from .head rfl (.single rfl))
    cases b <;> exact .head rfl (.head rfl t)

def queue (g : ℕ) (xs : List Bool) : List Bool :=
  replicate g true ++ false :: (xs ++ [false])

theorem queue_succ (g : ℕ) (xs : List Bool) :
    queue (g+1) xs = true :: queue g xs := by rw [queue, replicate_succ]; rfl

theorem push {b : Bool} {xs : List Bool} (h : Valid (b :: xs)) (g : ℕ) (l : List Bool) :
    Reaches step (fwd A l (queue (g+1) (b :: xs)))
      (back L l (queue (g+1) (b :: (xs ++ unit b)))) := by
  induction g generalizing l with
  | succ g ih =>
    rw [queue_succ, queue_succ]
    exact .head rfl ((ih (true :: l)).tail rfl)
  | zero =>
    simp only [queue, cons_append, append_assoc]
    cases h with
    | one h =>
      refine .head rfl (.head rfl (.head rfl ?_))
      exact (scan_tail h true (false :: true :: l)).trans (.head rfl (.single rfl))
    | pair h =>
      refine .head rfl (.head rfl (.head rfl (.head rfl ?_)))
      exact (scan_tail h false (false :: false :: true :: l)).trans
        (.head rfl (.head rfl (.head rfl (.head rfl (.single rfl)))))

theorem pop {b : Bool} {xs : List Bool} (h : Valid (b :: xs)) (g : ℕ) (l : List Bool) :
    Reaches step (fwd D l (queue g (b :: xs))) (back L l (queue (g+1) xs)) := by
  induction g generalizing l with
  | succ g ih =>
    rw [queue_succ, queue_succ (g+1)]
    exact .head rfl ((ih (true :: l)).tail rfl)
  | zero =>
    cases h
    · exact .head rfl (.head rfl (.single rfl))
    · exact .head rfl (.head rfl (.head rfl (.head rfl (.single rfl))))

theorem empty_pop (g : ℕ) (l : List Bool) :
    Halts step (fwd D l (queue g [])) := by
  induction g generalizing l with
  | succ g ih => exact halts_of_reaches (.single rfl) (ih (true :: l))
  | zero =>
    exact halts_of_reaches (.head rfl (.single rfl))
      (halts_now (a := fwd C (false :: true :: l) [false]) rfl)

end UTMs.Binary14

module

public import UTMs.Binary13.Program
public import UTMs.Binary14.Queue

/-!
# A parity queue

The marker and the data can begin with two consecutive zeros.
Two ones at the end of the gap let the machine repair that boundary.
An append also works on an empty queue.
-/

@[expose] public section

namespace UTMs.Binary13

open State List StateTransition
open Binary14 (Valid)

def queue (g : ℕ) (xs : List Bool) := replicate g true ++ false :: xs

theorem queue_succ (g : ℕ) (xs : List Bool) :
    queue (g+1) xs = true :: queue g xs := by rw [queue, replicate_succ]; rfl

def zeros : List Bool → Bool
  | [] => false
  | b :: w => (!b) ^^ zeros w

@[simp] theorem zeros_append (u v : List Bool) : zeros (u ++ v) = (zeros u ^^ zeros v) := by
  induction u with
  | nil => simp [zeros]
  | cons b u ih => simp only [cons_append,zeros,ih,Bool.xor_assoc]

/-- True denotes the short token S, false the long token T. -/
def token (b : Bool) := if b then [true,false,true] else [false,true,false,true]

@[simp] theorem zeros_token (b : Bool) : zeros (token b) = b := by cases b <;> rfl

theorem valid_token (b : Bool) : Valid (token b) := by
  cases b
  · exact .pair (.pair .nil)
  · exact .one (.pair .nil)

def scanner (b : Bool) := if b then B else A

theorem end_B (l : List Bool) :
    Reaches step (fwd B l [false]) (back L l (token true)) := by
  exact .head rfl (.head rfl (.head rfl (.head rfl (.head rfl (.head rfl
    (.head rfl (.head rfl (.single rfl))))))))

theorem scan_tail {w : List Bool} (h : Valid w) (b : Bool) (l : List Bool) :
    Reaches step (fwd (scanner b) (true :: l) w)
      (back L l (true :: (w ++ token (b ^^ zeros w)))) := by
  induction h generalizing l b with
  | nil =>
    cases b
    · exact .head rfl ((end_B (false :: true :: l)).tail rfl |>.tail rfl)
    · exact (end_B (true :: l)).tail rfl
  | one h ih =>
    simp only [zeros,Bool.not_true,Bool.false_xor]
    refine .head ?_ ((ih b (true :: l)).tail ?_)
    · cases b <;> rfl
    · rfl
  | pair h ih =>
    have t := (ih (!b) (false :: true :: l)).tail
      (show back M (true :: l) (false :: true :: (_ ++ token ((!b) ^^ zeros _)))
        ∈ step _ from rfl)
    simp only [zeros,Bool.not_true,Bool.not_false,Bool.false_xor,
      Bool.true_xor,Bool.xor_not,Bool.not_xor] at t ⊢
    cases b <;> exact .head rfl (.head rfl (t.tail rfl))

theorem push {w : List Bool} (h : Valid w) (g : ℕ) (l : List Bool) :
    Reaches step (fwd A l (queue (g+2) w))
      (back L l (queue (g+2) (w ++ token (!zeros w)))) := by
  induction g generalizing l with
  | succ g ih =>
    rw [queue_succ,queue_succ]
    exact .head rfl ((ih (true :: l)).tail rfl)
  | zero =>
    simp only [queue]
    cases h with
    | nil =>
      exact .head rfl (.head rfl (.head rfl ((end_B (false :: true :: true :: l)).trans
        (.head rfl (.head rfl (.single rfl))))))
    | one h =>
      simp only [zeros,Bool.not_true,Bool.false_xor]
      refine .head rfl (.head rfl (.head rfl (.head rfl ?_)))
      refine (scan_tail h true (false :: true :: true :: l)).trans ?_
      rw [Bool.true_xor]
      exact .head rfl (.head rfl (.single rfl))
    | pair h =>
      simp only [zeros,Bool.not_true,Bool.not_false,Bool.false_xor,
        Bool.true_xor,Bool.not_not]
      refine .head rfl (.head rfl (.head rfl (.head rfl (.head rfl ?_))))
      refine (scan_tail h false (false :: false :: true :: true :: l)).trans ?_
      rw [Bool.false_xor]
      exact .head rfl (.head rfl (.head rfl (.head rfl (.head rfl (.head rfl
        (.head rfl (.single rfl)))))))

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
      (halts_now (a := fwd P (false :: true :: l) [false]) rfl)

end UTMs.Binary13

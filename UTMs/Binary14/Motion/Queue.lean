module

public import UTMs.Binary14.Motion.Steps
public import UTMs.Binary14.Result.Readout

/-!
# Exact timing of the binary queue operations

A push travels to the far end of the data. A successful deletion
travels only to the marker and pays two extra moves on a zero. The
last unsuccessful deletion never returns across the gap.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open State List

namespace Clocked

theorem scan_tail {xs : List Bool} (h : Valid xs) (b : Bool) (l : List Bool) :
    Counted (2*xs.length+6+2*b.toNat) 1 (fwd (scanner b) (true :: l) (xs ++ [false]))
      (back L l (true :: (xs ++ (unit b ++ [false])))) := by
  induction h generalizing l with
  | nil => cases b <;> intro i <;> rfl
  | @one xs h ih =>
    rw [length_cons, show 2*(xs.length+1)+6+2*b.toNat = 2*xs.length+6+2*b.toNat+1+1 by omega]
    refine .head ?_ ((ih (true :: l)).tail ?_)
    · cases b <;> rfl
    · rfl
  | @pair xs h ih =>
    rw [length_cons, length_cons,
      show 2*(xs.length+1+1)+6+2*b.toNat = 2*xs.length+6+2*b.toNat+1+1+1+1 by omega]
    have t := (ih (false :: true :: l)).trans (j := 0)
      (show Counted 2 0 _ (back L l (true :: false :: true :: (_ ++ (unit b ++ [false]))))
        from .head rfl (.single rfl))
    cases b <;> exact .head rfl (.head rfl t)

theorem push {b : Bool} {xs : List Bool} (h : Valid (b :: xs)) (g : ℕ) (l : List Bool) :
    Counted (2*(g+1+(b :: xs).length)+9) 1 (fwd A l (queue (g+1) (b :: xs)))
      (back L l (queue (g+1) (b :: (xs ++ unit b)))) := by
  induction g generalizing l with
  | succ g ih =>
    rw [queue_succ, queue_succ, show 2*(g+1+1+(b :: xs).length)+9 =
      2*(g+1+(b :: xs).length)+9+1+1 by omega]
    exact .head rfl ((ih (true :: l)).tail rfl)
  | zero =>
    simp only [queue, cons_append, append_assoc]
    cases h with
    | @one xs h =>
      rw [length_cons, show 2*(0+1+(xs.length+1))+9 = 2*xs.length+6+2*true.toNat+2+3
        by simp; omega]
      refine .head rfl (.head rfl (.head rfl ?_))
      exact (scan_tail h true (false :: true :: l)).trans (j := 0) (.head rfl (.single rfl))
    | @pair xs h =>
      rw [length_cons, length_cons, show 2*(0+1+(xs.length+1+1))+9 = 2*xs.length+6+2*false.toNat+5+4
        by simp; omega]
      refine .head rfl (.head rfl (.head rfl (.head rfl ?_)))
      exact (scan_tail h false (false :: false :: true :: l)).trans (j := 0)
        (.head rfl (.head rfl (.head rfl (.head rfl (.single rfl)))))

theorem pop {b : Bool} {xs : List Bool} (h : Valid (b :: xs)) (g : ℕ) (l : List Bool) :
    Counted (2*g+3+2*(!b).toNat) 1 (fwd D l (queue g (b :: xs))) (back L l (queue (g+1) xs)) := by
  induction g generalizing l with
  | succ g ih =>
    rw [queue_succ, queue_succ (g+1), show 2*(g+1)+3+2*(!b).toNat =
      2*g+3+2*(!b).toNat+1+1 by omega]
    exact .head rfl ((ih (true :: l)).tail rfl)
  | zero => cases h <;> intro i <;> rfl

theorem empty (g : ℕ) (l : List Bool) :
    Counted (g+2) 1 (fwd D l (queue g []))
      (⟨C, false :: (replicate (g+1) true ++ l), false, []⟩ : Config) := by
  induction g generalizing l with
  | zero => intro i; rfl
  | succ g ih =>
    rw [queue_succ, replicate_succ' (n := g+1), append_assoc]
    exact .head rfl (ih (true :: l))

end Clocked

theorem scan_tail {xs : List Bool} (h : Valid xs) (b : Bool) (l : List Bool) :
    Moves (2*xs.length+6+2*b.toNat) (fwd (scanner b) (true :: l) (xs ++ [false]))
      (back L l (true :: (xs ++ (unit b ++ [false])))) :=
  (Clocked.scan_tail h b l).moves

theorem push {b : Bool} {xs : List Bool} (h : Valid (b :: xs)) (g : ℕ) (l : List Bool) :
    Moves (2*(g+1+(b :: xs).length)+9) (fwd A l (queue (g+1) (b :: xs)))
      (back L l (queue (g+1) (b :: (xs ++ unit b)))) :=
  (Clocked.push h g l).moves

theorem pop {b : Bool} {xs : List Bool} (h : Valid (b :: xs)) (g : ℕ) (l : List Bool) :
    Moves (2*g+3+2*(!b).toNat) (fwd D l (queue g (b :: xs))) (back L l (queue (g+1) xs)) :=
  (Clocked.pop h g l).moves

theorem empty (g : ℕ) (l : List Bool) :
    Moves (g+2) (fwd D l (queue g []))
      (⟨C, false :: (replicate (g+1) true ++ l), false, []⟩ : Config) :=
  (Clocked.empty g l).moves

theorem failed {q : List Bool} {d : ℕ} (hp : q.length+1 = 2^d) (t g : ℕ) :
    ∃ z, Moves (2*(2^d+t)+6 + (g+2+2)) (ready d t g (true :: q) []) z ∧ step z = none := by
  exact ⟨_, (issue d t g true q [] hp).trans (empty (g+2) _), rfl⟩

end UTMs.Binary14.Motion

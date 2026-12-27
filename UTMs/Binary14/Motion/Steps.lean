module

public import UTMs.Binary14.Runs

/-!
# Counting individual head moves

A delimiter-to-delimiter sweep is easiest to time with a cut at the
left edge of the program. Returning to that edge takes two extra
moves exactly when the last program bit is zero. At that point the
last bit is the command just executed, so the charge belongs to that
command and does not depend on the next one.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open State List Grill13

def Moves (n : ℕ) (x y : Config) := runFor step n x = some y

namespace Moves

variable {x y z : Config} {m n : ℕ}

theorem refl : Moves 0 x x := rfl
theorem single (h : step x = some y) : Moves 1 x y := by rw [Moves, runFor, h]; rfl

theorem trans (h : Moves m x y) (i : Moves n y z) : Moves (m+n) x z := by
  rw [Moves, runFor_add, show runFor step m x = some y from h]
  exact i

theorem head (h : step x = some y) (i : Moves n y z) : Moves (n+1) x z := by
  rw [Moves, runFor, h]; exact i

theorem tail (i : Moves n x y) (h : step y = some z) : Moves (n+1) x z := i.trans (.single h)

end Moves

/-- Exact head moves and D0 events over a single segment. -/
def Counted (n m : ℕ) (x y : Config) :=
  ∀ i, runFor (Watch.logged step) n (x,i) = some (y,i+m)

namespace Counted

open Watch

variable {x y z : Config} {m n j k : ℕ}

theorem moves (h : Counted n m x y) : Moves n x y :=
  erase_log (h 0)

theorem refl : Counted 0 0 x x := fun _ => rfl

theorem single (h : logged step (x,0) = some (y,0)) : Counted 1 0 x y := by
  intro i
  rw [runFor]
  unfold logged at *
  cases hs : step x <;> simp only [hs,Option.map_none,Option.map_some] at h ⊢
  · cases h
  split at h
  · cases h
  · rename_i he
    cases h
    rw [ite_eq_right he]; rfl

theorem trans (h : Counted n m x y) (i : Counted k j y z) : Counted (n+k) (m+j) x z := by
  intro a
  rw [runFor_add,h,Option.bind_some,i,Nat.add_assoc]

theorem head (h : logged step (x,0) = some (y,0)) (i : Counted n m y z) :
    Counted (n+1) m x z := by
  simpa only [Nat.add_comm 1,Nat.zero_add] using (single h).trans i

theorem tail (i : Counted n m x y) (h : logged step (y,0) = some (z,0)) :
    Counted (n+1) m x z := i.trans (.single h)

end Counted

def beginAt (u r : List Bool) := back L [false] (pairs u ++ false :: r)

def ready (d t g : ℕ) (prog data : List Bool) :=
  beginAt (replicate t false ++ encode d prog) (queue (g+2) data)

namespace Clocked

theorem read_pairs {u v : List Bool} {b : Bool} (h : Scan u v b) (l r : List Bool) :
    Counted (2*u.length) 0 (fwd U l (pairs u ++ r))
      (fwd (carry b) ((pairs v).reverse ++ l) r) := by
  induction h generalizing r with
  | nil => exact .refl
  | @snoc u v b _ c ih =>
    rw [pairs_append, pairs_append, append_assoc, reverse_append, append_assoc,
      length_append, length_singleton, Nat.mul_succ]
    refine (ih _).trans (j := 0) ?_
    cases b <;> cases c <;> exact .head rfl (.single rfl)

theorem return_pairs (u l r : List Bool) :
    Counted (2*u.length) 0 (back L ((pairs u).reverse ++ l) r) (back L l (pairs u ++ r)) := by
  induction u generalizing l with
  | nil => exact .refl
  | cons b u ih =>
    rw [show pairs (b :: u) = [true, b] ++ pairs u from rfl, reverse_append,
      append_assoc, append_assoc, length_cons, Nat.mul_succ]
    refine (ih _).trans (j := 0) ?_
    cases b <;> exact .head rfl (.single rfl)

theorem scanned {u v : List Bool} {b : Bool} (h : Scan u v b) (hn : u ≠ []) (r : List Bool) :
    Counted (2*u.length+3+2*(!b).toNat) 0
      (back L (memory (false :: v)) r)
      (back L [false] (pairs (false :: v) ++ false :: r)) := by
  cases h with
  | nil => contradiction
  | @snoc u v c h b =>
    have he : u.length = v.length := by
      induction h with
      | nil => rfl
      | snoc _ _ ih => simp [ih]
    rw [length_append, length_singleton, he,
      show false :: (v ++ [b]) = (false :: v) ++ [b] from rfl,
      memory, pairs_append, reverse_append, append_assoc, append_assoc,
      show 2*(v.length+1)+3+2*(!b).toNat = (3+2*(!b).toNat)+2*(false :: v).length by
        rw [length_cons]; omega]
    refine Counted.trans ?_ (return_pairs (false :: v) [false] _)
    cases b
    all_goals first
      | exact .head rfl (.head rfl (.single rfl))
      | exact .head rfl (.head rfl (.head rfl (.head rfl (.single rfl))))

theorem outward {u v : List Bool} {b : Bool} (h : Scan u v b) (r : List Bool) :
    Counted (2*u.length+6) 0 (beginAt u r) (fwd (command b) (memory (false :: v)) r) := by
  have turn : Counted 5 0 (beginAt u r) (fwd U [false, true, false] (pairs u ++ false :: r)) :=
    .head rfl (.head rfl (.head rfl (.head rfl (.single rfl))))
  rw [show 2*u.length+6 = 5+2*u.length+1 by omega]
  refine (turn.trans (read_pairs h _ _)).tail ?_
  rw [memory, show pairs (false :: v) = [true, false] ++ pairs v from rfl, reverse_append,
    append_assoc]
  cases b <;> rfl

theorem issue (d t g : ℕ) (b : Bool) (p w : List Bool)
    (hp : p.length+1 = 2^d) :
    Counted (2*(2^d+t)+6) 0 (ready d t g (b :: p) w)
      (fwd (command b) (store d (t+1) (p ++ [b])) (queue (g+2) w)) := by
  have h := outward (scan_zeros (scan_encode d b p hp) t) (queue (g+2) w)
  rw [length_append, length_replicate, packed_length (w := b :: p) hp, Nat.add_comm t] at h
  rw [store, replicate_succ, cons_append]
  exact h

theorem retreat (d t g : ℕ) (b : Bool) (p w : List Bool)
    (hp : p.length+1 = 2^d) :
    Counted (2*(2^d+t)+3+2*(!b).toNat) 0 (running d (t+1) g (p ++ [b]) w)
      (ready d (t+1) g (p ++ [b]) w) := by
  have hn := packed_ne_nil (d := d) (w := b :: p) hp
  have h := scanned (scan_zeros (scan_encode d b p hp) t) (by simp [hn]) (queue (g+2) w)
  rw [length_append, length_replicate, packed_length (w := b :: p) hp, Nat.add_comm t] at h
  rw [running, ready, store, replicate_succ, cons_append]
  exact h

end Clocked

theorem read_pairs {u v : List Bool} {b : Bool} (h : Scan u v b) (l r : List Bool) :
    Moves (2*u.length) (fwd U l (pairs u ++ r))
      (fwd (carry b) ((pairs v).reverse ++ l) r) :=
  (Clocked.read_pairs h l r).moves

theorem return_pairs (u l r : List Bool) :
    Moves (2*u.length) (back L ((pairs u).reverse ++ l) r) (back L l (pairs u ++ r)) :=
  (Clocked.return_pairs u l r).moves

theorem scanned {u v : List Bool} {b : Bool} (h : Scan u v b) (hn : u ≠ []) (r : List Bool) :
    Moves (2*u.length+3+2*(!b).toNat)
      (back L (memory (false :: v)) r)
      (back L [false] (pairs (false :: v) ++ false :: r)) :=
  (Clocked.scanned h hn r).moves

theorem outward {u v : List Bool} {b : Bool} (h : Scan u v b) (r : List Bool) :
    Moves (2*u.length+6) (beginAt u r) (fwd (command b) (memory (false :: v)) r) :=
  (Clocked.outward h r).moves

theorem issue (d t g : ℕ) (b : Bool) (p w : List Bool)
    (hp : p.length+1 = 2^d) :
    Moves (2*(2^d+t)+6) (ready d t g (b :: p) w)
      (fwd (command b) (store d (t+1) (p ++ [b])) (queue (g+2) w)) :=
  (Clocked.issue d t g b p w hp).moves

theorem retreat (d t g : ℕ) (b : Bool) (p w : List Bool)
    (hp : p.length+1 = 2^d) :
    Moves (2*(2^d+t)+3+2*(!b).toNat) (running d (t+1) g (p ++ [b]) w)
      (ready d (t+1) g (p ++ [b]) w) :=
  (Clocked.retreat d t g b p w hp).moves

end UTMs.Binary14.Motion

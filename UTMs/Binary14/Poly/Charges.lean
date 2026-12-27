module

public import UTMs.Binary14.Poly.Invariant

/-!
# Counting packet operations from the selected stack length

In the selection loop, clock marks halve exactly, candidate marks
halve rounding up, and length marks halve rounding down. The costs of
the clock and length tracks telescope. Only the sum of the numbers
of surviving candidates needs to be computed separately.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List Parity

def splits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a => (a+1)/2 + splits k ((a+1)/2)

def triggers (m : List Record) (t : List Bool) : Stage → ℕ
  | .check => marks id t
  | .choose => marks Record.pick m
  | .count | .push => marks Record.size m
  | .pop => marks picked m

theorem signal_count (m : List Record) (t : List Bool) (s : Stage) :
    marks (signal s) (row m t) = triggers m t s := by
  cases s <;> simp [marks,signal,triggers,row,Function.comp_def,
    map_const',count_replicate]
  rfl

variable {Q : Type} (M : Binary.Machine Q)

theorem charge (q : Q) (b : Bool) (s : Stage) (m : List Record) (t : List Bool) :
    (machine M).charge ⟨q,b,s⟩ (row m t) =
      28*(m.length+t.length+1) + 2*((triggers m t s+1)/2) := by
  rw [Controller.charge,row_length,← signal_count]
  rfl

theorem chosen_size (m : List Record) :
    marks Record.size (choose m) = marks Record.size m := by
  rw [marks,choose,thin_preserve _ chooseOne Record.size (fun _ _ => rfl)]
  rfl

theorem initial_pick (d : Dir) (w : List Value) :
    marks Record.pick (w.map (init d)) = (stack d w).length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [map_cons,marks_cons,ih,stack_cons,length_append]
    cases he : x.readAt d <;> simp [init,he]

/-- At the last clock check, zero or one size marks survive.
Their cost is included in the following push. -/
def selection (k n : ℕ) (m ms : List Record) :=
  28*((3*k+1)*n) +
    2*(2^k + splits k (marks Record.pick m) + marks Record.size m - marks Record.size ms)

def cycleCost (k n : ℕ) (m : List Record) :=
  28*(3*n) +
    2*(2^k + (marks Record.pick m+1)/2 + (marks Record.size m+1)/2)

theorem selection_succ (k n : ℕ) (m ms : List Record) (hs : marks Record.size ms ≤ 1) :
    cycleCost k n m + selection k n (shrink (choose m)) ms = selection (k+1) n m ms := by
  rw [cycleCost,selection,selection,splits,filtered_pick,filtered_size,Nat.pow_succ,
    show 3*(k+1)+1 = 3+(3*k+1) by omega,Nat.add_mul 3 (3*k+1)]
  have := Nat.two_pow_pos k
  omega

end UTMs.Binary14.Poly

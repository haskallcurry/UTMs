module

public import UTMs.Binary14.Watch
public import UTMs.Grill13.Encoder

/-!
# The binary program reader

All these sweeps avoid D reading zero.
The program consists of pairs `1b` followed by a single zero. L and M return
over the program, then U, V, W and X compute its inclusive prefix XOR.
One neutral pair is added at the left on each sweep.
-/

@[expose] public section

namespace UTMs.Binary14

open State List StateTransition Grill13 Watch

/-- The physical layout in reading order. -/
def pairs (xs : List Bool) := xs.flatMap fun b => [true, b]

@[simp] theorem pairs_append (u v : List Bool) : pairs (u ++ v) = pairs u ++ pairs v :=
  flatMap_append

def carry (b : Bool) : State := if b then W else U
def command (b : Bool) : State := if b then D else A

theorem read_pairs_quiet {u v : List Bool} {b : Bool} (h : Scan u v b)
    (l r : List Bool) :
    Reaches quiet (fwd U l (pairs u ++ r))
      (fwd (carry b) ((pairs v).reverse ++ l) r) := by
  induction h generalizing r with
  | nil => exact .refl
  | @snoc u v b _ c ih =>
    rw [pairs_append, pairs_append, append_assoc, reverse_append, append_assoc]
    refine (ih _).trans ?_
    cases b <;> cases c <;> exact .head rfl (.single rfl)

theorem read_pairs {u v : List Bool} {b : Bool} (h : Scan u v b)
    (l r : List Bool) :
    Reaches step (fwd U l (pairs u ++ r))
      (fwd (carry b) ((pairs v).reverse ++ l) r) :=
  plain (read_pairs_quiet h l r)

theorem return_pairs_quiet (u l r : List Bool) :
    Reaches quiet (back L ((pairs u).reverse ++ l) r)
      (back L l (pairs u ++ r)) := by
  induction u generalizing l with
  | nil => exact .refl
  | cons b u ih =>
    rw [show pairs (b :: u) = [true, b] ++ pairs u from rfl, reverse_append,
      append_assoc, append_assoc]
    refine (ih _).trans ?_
    cases b <;> exact .head rfl (.single rfl)

theorem return_pairs (u l r : List Bool) :
    Reaches step (back L ((pairs u).reverse ++ l) r)
      (back L l (pairs u ++ r)) :=
  plain (return_pairs_quiet u l r)

/-- Cross the delimiter and the final data bit, including the double-zero case. -/
theorem enter_program_quiet (u l r : List Bool) (hu : u ≠ []) :
    Reaches₁ quiet (back L (false :: ((pairs u).reverse ++ l)) r)
      (back L l (pairs u ++ false :: r)) := by
  obtain ⟨b, vs, he⟩ := exists_cons_of_ne_nil (show u.reverse ≠ [] by simpa)
  have he' : u = vs.reverse ++ [b] := by
    simpa using congrArg List.reverse he
  rw [he']
  generalize vs.reverse = v
  rw [pairs_append, reverse_append, append_assoc, append_assoc]
  refine Relation.TransGen.trans_left ?_ (return_pairs_quiet v l (pairs [b] ++ false :: r))
  cases b
  all_goals first
    | exact .head rfl (.head rfl (.single rfl))
    | exact .head rfl (.head rfl (.head rfl (.head rfl (.single rfl))))

theorem enter_program (u l r : List Bool) (hu : u ≠ []) :
    Reaches₁ step (back L (false :: ((pairs u).reverse ++ l)) r)
      (back L l (pairs u ++ false :: r)) :=
  plain₁ (enter_program_quiet u l r hu)

/-- One explicit trailing blank on the left suffices for the invariant. -/
def memory (u : List Bool) := false :: ((pairs u).reverse ++ [false])

theorem read_command_quiet {u v : List Bool} {b : Bool} (h : Scan u v b)
    (hu : u ≠ []) (r : List Bool) :
    Reaches₁ quiet (back L (memory u) r)
      (fwd (command b) (memory (false :: v)) r) := by
  refine (enter_program_quiet u [false] r hu).trans_left ?_
  have turn : Reaches quiet (back L [false] (pairs u ++ false :: r))
      (fwd U [false, true, false] (pairs u ++ false :: r)) := by
    exact .head rfl (.head rfl (.head rfl (.head rfl (.single rfl))))
  refine turn.trans ((read_pairs_quiet h _ _).trans ?_)
  rw [memory, show pairs (false :: v) = [true, false] ++ pairs v from rfl, reverse_append,
    append_assoc]
  cases b <;> exact .single rfl

theorem read_command {u v : List Bool} {b : Bool} (h : Scan u v b)
    (hu : u ≠ []) (r : List Bool) :
    Reaches₁ step (back L (memory u) r)
      (fwd (command b) (memory (false :: v)) r) :=
  plain₁ (read_command_quiet h hu r)

theorem scan_zeros {u v : List Bool} {b : Bool} (h : Scan u v b) (t : ℕ) :
    Scan (replicate t false ++ u) (replicate t false ++ v) b := by
  induction h with
  | nil =>
    simp only [append_nil]
    induction t with
    | zero => exact .nil
    | succ t ih => rw [replicate_succ']; exact ih.snoc false
  | snoc _ c ih =>
    rw [← append_assoc, ← append_assoc]
    exact ih.snoc c

def store (d t : ℕ) (cmds : List Bool) := memory (replicate t false ++ encode d cmds)

theorem packed_length {d : ℕ} {w : List Bool} (h : w.length = 2^d) :
    (encode d w).length = 2^d := by
  rw [Encoder.encode_periodic d w h]
  suffices ∀ n f, (Encoder.row n f).length = n from this _ _
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih => intro f; rw [Encoder.row, length_append, ih]; rfl

theorem packed_ne_nil {d : ℕ} {w : List Bool} (h : w.length = 2^d) :
    encode d w ≠ [] := by
  intro he
  have hp := packed_length h
  rw [he, length_nil] at hp
  exact (Nat.pow_pos (by decide : 0 < 2) (n := d)).ne hp

theorem next_command_quiet (d t : ℕ) (b : Bool) (bs r : List Bool)
    (hw : bs.length + 1 = 2^d) :
    Reaches₁ quiet (back L (store d t (b :: bs)) r)
      (fwd (command b) (store d (t+1) (bs ++ [b])) r) := by
  have h := scan_encode d b bs hw
  have hne := packed_ne_nil (d := d) (w := b :: bs) hw
  rw [store, store, replicate_succ, cons_append]
  exact read_command_quiet (scan_zeros h t) (by simp [hne]) r

theorem next_command (d t : ℕ) (b : Bool) (bs r : List Bool)
    (hw : bs.length + 1 = 2^d) :
    Reaches₁ step (back L (store d t (b :: bs)) r)
      (fwd (command b) (store d (t+1) (bs ++ [b])) r) :=
  plain₁ (next_command_quiet d t b bs r hw)

end UTMs.Binary14

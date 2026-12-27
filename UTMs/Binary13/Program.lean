module

public import UTMs.Binary13.Machine
public import UTMs.Binary14.Program

/-!
# Program sweeps

The left turn inserts a neutral pair. On the way back a zero output at
the delimiter needs the preceding pair to be 11. An append immediately
following a deletion has this property.
-/

@[expose] public section

namespace UTMs.Binary13

open State List StateTransition Grill13
open Binary14 (pairs pairs_append scan_zeros)

def carry (b : Bool) : State := if b then W else U
def command (b : Bool) : State := if b then D else A

theorem read_pairs {u v : List Bool} {b : Bool} (h : Scan u v b)
    (l r : List Bool) :
    Reaches step (fwd U l (pairs u ++ r))
      (fwd (carry b) ((pairs v).reverse ++ l) r) := by
  induction h generalizing r with
  | nil => exact .refl
  | @snoc u v b _ c ih =>
    rw [pairs_append, pairs_append, append_assoc, reverse_append, append_assoc]
    refine (ih _).trans ?_
    cases b <;> cases c <;> exact .head rfl (.single rfl)

theorem return_pairs (u l r : List Bool) :
    Reaches step (back L ((pairs u).reverse ++ l) r)
      (back L l (pairs u ++ r)) := by
  induction u generalizing l with
  | nil => exact .refl
  | cons b u ih =>
    rw [show pairs (b :: u) = [true, b] ++ pairs u from rfl, reverse_append,
      append_assoc, append_assoc]
    refine (ih _).trans ?_
    cases b <;> exact .head rfl (.single rfl)

def memory (v : List Bool) := false :: ((pairs v).reverse ++ [false])
def turn (u r : List Bool) := back L [false] (pairs u ++ false :: r)

theorem read_command {u v : List Bool} {b : Bool} (h : Scan u v b) (r : List Bool) :
    Reaches₁ step (turn u r) (fwd (command b) (memory (false :: v)) r) := by
  have ht : Reaches₁ step (turn u r)
      (fwd U [false, true, false] (pairs u ++ false :: r)) := by
    exact .head rfl (.head rfl (.head rfl (.head rfl (.single rfl))))
  refine ht.trans_left ((read_pairs h _ _).trans ?_)
  rw [memory, show pairs (false :: v) = [true, false] ++ pairs v from rfl, reverse_append,
    append_assoc]
  cases b <;> exact .single rfl

theorem return_D (v r : List Bool) :
    Reaches step (back L (memory (v ++ [true])) r) (turn (v ++ [true]) r) := by
  rw [turn,memory,pairs_append,reverse_append,append_assoc,append_assoc]
  refine Relation.ReflTransGen.trans ?_ (return_pairs v [false] (pairs [true] ++ false :: r))
  exact .head rfl (.head rfl (.single rfl))

theorem return_A (v r : List Bool) :
    Reaches step (back L (memory (v ++ [true,false])) r) (turn (v ++ [true,false]) r) := by
  rw [turn,memory,pairs_append,reverse_append,append_assoc,append_assoc]
  refine Relation.ReflTransGen.trans ?_ (return_pairs v [false] (pairs [true,false] ++ false :: r))
  exact .head rfl (.head rfl (.head rfl (.head rfl (.head rfl (.head rfl
    (.head rfl (.head rfl (.single rfl))))))))

def Last (u : List Bool) := ∃ v, u = v ++ [true]

theorem scan_end {u v : List Bool} {b : Bool} (h : Scan u v b) :
    u = [] ∧ v = [] ∧ b = false ∨ ∃ a c w, Scan a w c ∧ u = a ++ [c ^^ b] ∧ v = w ++ [b] := by
  cases h with
  | nil => exact .inl ⟨rfl,rfl,rfl⟩
  | snoc h _ => exact .inr ⟨_,_,_,h,rfl,rfl⟩

theorem ends_D {u v : List Bool} (h : Scan u v true) : Last (false :: v) := by
  rcases scan_end h with ⟨_,_,h'⟩ | ⟨_,_,w,_,_,rfl⟩
  · contradiction
  · exact ⟨false :: w,rfl⟩

theorem ends_A {u v : List Bool} (h : Scan u v false) (hu : Last u) :
    ∃ w, false :: v = w ++ [true,false] := by
  obtain ⟨a,rfl⟩ := hu
  rcases scan_end h with ⟨h',_⟩ | ⟨a',c,w,h',he,rfl⟩
  · simp at h'
  · have hc : c = true := by simpa using (congrArg List.getLast? he).symm
    subst c
    obtain ⟨z,hz⟩ := ends_D h'
    exact ⟨z,by rw [← cons_append,hz,append_assoc]; rfl⟩

def program (d n : ℕ) (cmds : List Bool) := replicate n false ++ encode d cmds

theorem scan (d n : ℕ) (b : Bool) (bs : List Bool) (hw : bs.length + 1 = 2^d) :
    Scan (program d n (b :: bs)) (program d n (bs ++ [b])) b :=
  scan_zeros (scan_encode d b bs hw) n

theorem program_succ (d n : ℕ) (cs : List Bool) :
    program d (n+1) cs = false :: program d n cs := by rw [program,replicate_succ]; rfl

end UTMs.Binary13

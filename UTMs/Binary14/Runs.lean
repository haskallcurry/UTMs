module

public import UTMs.Binary14.Queue

/-!
# From sweeps to runs

The instructions for one run are k copies of A followed by D. A chunk
relates a list of complete runs to the bits it consumes and produces.
At the last D0 the whole resulting queue is visible to the right.
-/

@[expose] public section

namespace UTMs.Binary14

open State List StateTransition Watch

def copies {α : Type} (n : ℕ) (u : List α) := (replicate n u).flatten

@[simp] theorem copies_zero {α : Type} (u : List α) : copies 0 u = [] := rfl

theorem copies_succ {α : Type} (n : ℕ) (u : List α) :
    copies (n+1) u = u ++ copies n u := by simp [copies, replicate_succ]

theorem copies_add {α : Type} (m n : ℕ) (u : List α) :
    copies (m+n) u = copies m u ++ copies n u := by
  simp only [copies, replicate_add, flatten_append]

theorem copies_singleton {α : Type} (n : ℕ) (a : α) : copies n [a] = replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_succ, ih, replicate_succ]; rfl

@[simp] theorem length_copies {α : Type} (n : ℕ) (u : List α) :
    (copies n u).length = n * u.length := by
  induction n with
  | zero => simp
  | succ n ih => rw [copies_succ, length_append, ih, Nat.succ_mul, Nat.add_comm]

theorem Valid.copies {u : List Bool} (h : Valid u) (n : ℕ) : Valid (copies n u) := by
  induction n with
  | zero => exact .nil
  | succ n ih => rw [copies_succ]; exact h.append ih

def cmds (k : ℕ) := replicate k false ++ [true]

def running (d t g : ℕ) (program data : List Bool) : Config :=
  back L (store d t program) (queue (g+2) data)

theorem one_run_span {d k : ℕ} {b : Bool} {xs rest : List Bool}
    (hw : (cmds k ++ rest).length = 2^d) (hx : Valid (b :: xs)) (t g : ℕ) :
    Span (cmds k).length (running d t g (cmds k ++ rest) (b :: xs))
      (running d (t+(cmds k).length) (g+1) (rest ++ cmds k) (xs ++ copies k (unit b)))
      (xs ++ copies k (unit b) ++ [false]) := by
  induction k generalizing t xs rest with
  | zero =>
    simp only [cmds, replicate_zero, nil_append, singleton_append, copies_zero, append_nil,
      length_cons, length_nil] at *
    exact Span.of_prefix (next_command_quiet d t true rest _ hw).to_reflTransGen (pop_span hx (g+2) _)
  | succ k ih =>
    rw [show cmds (k+1) = false :: cmds k by rw [cmds, replicate_succ]; rfl, cons_append] at *
    have hp := Span.of_prefix
      (next_command_quiet d t false (cmds k ++ rest) (queue (g+2) (b :: xs)) hw).to_reflTransGen
      (push_span hx (g+1) _)
    have h' := ih (rest := rest ++ [false]) (xs := xs ++ unit b) (by
      simp only [length_append, length_cons, length_nil] at hw ⊢
      omega) (hx.append (valid_unit b)) (t+1)
    rw [length_cons, copies_succ,
      show t + ((cmds k).length + 1) = t + 1 + (cmds k).length by omega]
    simp only [append_assoc, singleton_append] at hp h' ⊢
    rw [Nat.add_comm (cmds k).length 1]
    exact hp.trans h'

theorem one_run {d k : ℕ} {b : Bool} {xs rest : List Bool}
    (hw : (cmds k ++ rest).length = 2^d) (hx : Valid (b :: xs)) (t g : ℕ) :
    Reaches₁ step (running d t g (cmds k ++ rest) (b :: xs))
      (running d (t+(cmds k).length) (g+1) (rest ++ cmds k) (xs ++ copies k (unit b))) :=
  (one_run_span hw hx t g).forget

theorem end_run {d : ℕ} {rest : List Bool} (hw : (true :: rest).length = 2^d)
    (t g : ℕ) : Halts step (running d t g (true :: rest) []) :=
  halts_of_reaches (next_command d t true rest _ hw).to_reflTransGen (empty_pop (g+2) _)

/-- Consume input in queue order, appending the output behind any unread suffix. -/
inductive Chunk : List Bool → List Bool → List Bool → Prop
  | nil : Chunk [] [] []
  | cons {p u v : List Bool} (k : ℕ) (b : Bool) : Chunk p u v →
      Chunk (cmds k ++ p) (b :: u) (copies k (unit b) ++ v)

namespace Chunk

variable {p u v p' u' v' : List Bool}

theorem single (k : ℕ) (b : Bool) : Chunk (cmds k) [b] (copies k (unit b)) := by
  simpa only [append_nil] using cons k b nil

theorem append (h : Chunk p u v) (h' : Chunk p' u' v') :
    Chunk (p ++ p') (u ++ u') (v ++ v') := by
  induction h with
  | nil => exact h'
  | cons k b _ ih => rw [append_assoc, cons_append, append_assoc]; exact cons k b ih

theorem run_span {d : ℕ} (h : Chunk p u v) (rest xs : List Bool)
    (hw : (p ++ rest).length = 2^d) (hx : Valid (u ++ xs))
    (t g : ℕ) (hne : u ≠ []) :
    Span p.length (running d t g (p ++ rest) (u ++ xs))
      (running d (t+p.length) (g+u.length) (rest ++ p) (xs ++ v))
      (xs ++ v ++ [false]) := by
  induction h generalizing rest xs t g with
  | nil => contradiction
  | @cons p u v k b h ih =>
    rw [append_assoc] at hw ⊢
    rw [cons_append] at hx ⊢
    have hs := one_run_span hw hx t g
    cases u with
    | nil =>
      cases h
      simpa only [nil_append, append_nil, length_nil, length_cons] using hs
    | cons a u =>
      have hr := ih (rest ++ cmds k) (xs ++ copies k (unit b))
        (by simp only [length_append] at hw ⊢; omega)
        (by rw [← append_assoc]; exact hx.tail.append ((valid_unit b).copies k))
        (t + (cmds k).length) (g+1) (by simp)
      rw [length_append, length_cons, ← Nat.add_assoc,
        show g + ((a :: u).length + 1) = g + 1 + (a :: u).length by omega]
      simp only [append_assoc] at hs hr ⊢
      exact hs.trans hr

theorem run {d : ℕ} (h : Chunk p u v) (rest xs : List Bool)
    (hw : (p ++ rest).length = 2^d) (hx : Valid (u ++ xs))
    (t g : ℕ) (hne : u ≠ []) :
    Reaches₁ step (running d t g (p ++ rest) (u ++ xs))
      (running d (t+p.length) (g+u.length) (rest ++ p) (xs ++ v)) :=
  (run_span h rest xs hw hx t g hne).forget

end Chunk

end UTMs.Binary14

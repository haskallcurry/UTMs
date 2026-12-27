module

public import UTMs.Binary14.Motion.Trip

/-!
# Exact timing of arbitrary chunks

The labels and grouping of a compilation do not enter this proof.
A chunk of the cyclic program is timed using only its emitted bits,
the size of the queue, the number of deletions and the program clock.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open State List

theorem issue_run {d k : ℕ} {b : Bool} {xs rest : Bits}
    (hw : (cmds k ++ rest).length = 2^d) (hx : Valid (b :: xs)) (t g : ℕ) :
    Trip (2^d) t g 1 (Stats.ofBits (copies k (unit b))) (b :: xs) (xs ++ copies k (unit b))
      (ready d t g (cmds k ++ rest) (b :: xs))
      (ready d (t+(cmds k).length) (g+1) (rest ++ cmds k) (xs ++ copies k (unit b))) := by
  induction k generalizing t xs rest with
  | zero =>
    simp only [cmds, replicate_zero, nil_append, singleton_append, copies_zero, append_nil,
      length_cons, length_nil] at *
    exact pop_trip hw hx t g
  | succ k ih =>
    rw [show cmds (k+1) = false :: cmds k by rw [cmds, replicate_succ]; rfl, cons_append] at *
    have hp := push_trip hw hx t g
    have h' := ih (rest := rest ++ [false]) (xs := xs ++ unit b) (by
      simp only [length_append, length_cons, length_nil] at hw ⊢
      omega) (hx.append (valid_unit b)) (t+1)
    rw [length_cons, copies_succ, Stats.ofBits_append,
      show t + ((cmds k).length + 1) = t + 1 + (cmds k).length by omega]
    have he : (Stats.ofBits (unit b)).ones = 1 := by cases b <;> rfl
    simp only [append_assoc, singleton_append] at hp h' ⊢
    refine Trip.trans (e := 1) hp ?_
    rw [he, Nat.zero_add]
    exact h'

theorem chunk_length {p u v : Bits} (h : Chunk p u v) :
    u.length + (Stats.ofBits v).ones = p.length := by
  induction h with
  | nil => rfl
  | @cons p u v k b h ih =>
    have he : (Stats.ofBits (unit b)).ones = 1 := by cases b <;> rfl
    rw [Stats.ofBits_append, Stats.app_ones, Stats.ofBits_copies, Stats.repeated, cmds,
      length_append, length_append, length_replicate, length_singleton, length_cons]
    simp only [he, Nat.mul_one]
    omega

theorem chunk {p u v : Bits} {d : ℕ} (h : Chunk p u v) (rest xs : Bits)
    (hw : (p ++ rest).length = 2^d) (hx : Valid (u ++ xs)) (t g : ℕ) :
    Trip (2^d) t g u.length (Stats.ofBits v) (u ++ xs) (xs ++ v)
      (ready d t g (p ++ rest) (u ++ xs))
      (ready d (t+p.length) (g+u.length) (rest ++ p) (xs ++ v)) := by
  induction h generalizing rest xs t g with
  | nil =>
    simp only [nil_append, append_nil, length_nil, Nat.add_zero]
    exact .refl
  | @cons p u v k b h ih =>
    rw [append_assoc] at hw ⊢
    rw [cons_append] at hx ⊢
    have hs := issue_run hw hx t g
    have hr := ih (rest ++ cmds k) (xs ++ copies k (unit b))
      (by simp only [length_append] at hw ⊢; omega)
      (by rw [← append_assoc]; exact hx.tail.append ((valid_unit b).copies k))
      (t + (cmds k).length) (g+1)
    rw [length_append, length_cons, ← Nat.add_assoc,
      show g + (u.length + 1) = g + 1 + u.length by omega, Stats.ofBits_append,
      Nat.add_comm u.length 1]
    simp only [append_assoc] at hs hr ⊢
    refine Trip.trans hs ?_
    have he : 1 + (Stats.ofBits (copies k (unit b))).ones = (cmds k).length :=
      chunk_length (Chunk.single k b)
    rw [he]
    exact hr

end UTMs.Binary14.Motion

module

public import UTMs.Grill13.Queue

/-!
# Command sequences

A zero output orders one state-1 sweep. A one orders a state-0 sweep,
then an automatic state-1 sweep when the pending `q` is read. We stop
just before that automatic sweep on the final one of a run.
-/

@[expose] public section

namespace UTMs.Grill13

open List StateTransition

inductive Reply : Bool → List Sym → List Sym → Prop
  | zero {r r'} : Action true r r' → Reply false r r'
  | one {r m r'} : Action false r m → Action true m r' → Reply true r r'

inductive Replies : List Bool → List Sym → List Sym → Prop
  | nil {r} : Replies [] r r
  | cons {b bs r m r'} : Reply b r m → Replies bs m r' → Replies (b :: bs) r r'

theorem Replies.append {u v : List Bool} {r m r' : List Sym}
    (hu : Replies u r m) (hv : Replies v m r') : Replies (u ++ v) r r' := by
  induction hu with
  | nil => exact hv
  | cons h _ ih => exact .cons h (ih hv)

def memory (d t : ℕ) (w : List Bool) := store t (encode d w)

/-- Execute one bit of the command stream, including the automatic sweep. -/
theorem Reply.execute {b : Bool} {r r' : List Sym} (h : Reply b r r')
    (d t : ℕ) (bs : List Bool) (hw : bs.length + 1 = 2^d) :
    Reaches step (request (memory d t (b :: bs)) r)
      (request (memory d (t+1) (bs ++ [b])) r') := by
  have hs := scan_encode d b bs hw
  refine (hs.sweep t r).trans ?_
  cases h with
  | zero h => exact (h _).to_reflTransGen
  | one h₁ h₂ =>
    exact (h₁ _).to_reflTransGen.trans (.head (hs.finish _ _) (h₂ _).to_reflTransGen)

theorem Replies.execute {u : List Bool} {r r' : List Sym} (h : Replies u r r')
    (d t : ℕ) (v : List Bool) (hw : u.length + v.length = 2^d) :
    Reaches step (request (memory d t (u ++ v)) r)
      (request (memory d (t+u.length) (v ++ u)) r') := by
  induction h generalizing t v with
  | nil => simp only [length_nil, Nat.add_zero, nil_append, append_nil]; exact .refl
  | @cons b bs _ _ _ h _ ih =>
    rw [length_cons] at hw
    rw [cons_append]
    refine (h.execute d t (bs ++ v) (by rw [length_append]; omega)).trans ?_
    have h' := ih (t+1) (v ++ [b]) (by rw [length_append, length_singleton]; omega)
    rw [show t+1+bs.length = t+(b :: bs).length by simp; omega] at h'
    simpa only [Reaches, append_assoc, singleton_append] using h'

theorem delay (n m k : ℕ) (bs : List Bool) :
    Replies (replicate k false) (blocked n (m+1) bs) (blocked n (m+1) bs) := by
  induction k with
  | zero => exact .nil
  | succ k ih => exact .cons (.zero (ignore_blocked _ _ _)) ih

/-- Two more inversions preserve all existing bits and add the next pair. -/
theorem build_grill (n k : ℕ) (bs : List Bool) :
    ∃ ys, Replies (replicate (2*k+1) false) (busy n bs) (busy n ys) ∧
      ys.map (!·) = bs ++ Grill.grill k := by
  induction k with
  | zero =>
    exact ⟨_, .cons (.zero (extend_busy n bs)) .nil, by simp [Grill.grill, Function.comp_def]⟩
  | succ k ih =>
    obtain ⟨ys, hys, hy⟩ := ih
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, replicate_add]
    refine ⟨_, hys.append (.cons (.zero (extend_busy _ _))
                              (.cons (.zero (extend_busy _ _)) .nil)), ?_⟩
    simp [hy, Grill.grill_snoc, Function.comp_def]

/-- All the bits of a run except the final one. Extra zeros immediately
before the last bit allow padding without changing the action. -/
def body (k extra : ℕ) : List Bool :=
  replicate (2*k+1) false ++ [true] ++ replicate extra false

/-- Consuming the front bit and processing the body always leaves one blocker. -/
theorem run_body (n k extra : ℕ) (b : Bool) (bs : List Bool) :
    ∃ r, Action true (ready n (b :: bs)) r ∧
      Replies (body k extra) r
        (blocked (n+1) 1 (bs ++ if b then Grill.grill k else [])) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, append_nil]
    refine ⟨_, consume_zero n bs, .append (.append (delay n 1 _ bs) ?_) (delay (n+1) 0 extra bs)⟩
    exact .cons (.one (unblock _ _ _) (ignore_blocked _ _ _)) .nil
  · obtain ⟨ys, hys, hy⟩ := build_grill (n+1) k bs
    simp only [↓reduceIte, ← hy]
    refine ⟨_, consume_one n bs, .append (.append hys ?_) (delay (n+1) 0 extra _)⟩
    exact .cons (.one (close_busy _ _) (ignore_blocked _ _ _)) .nil

/-- The state-0 part of the last one removes the final blocker. The resulting
state-1 command is precisely the start of the next run. -/
theorem finish_run (d t n : ℕ) (bs v : List Bool) (hw : v.length + 1 = 2^d) :
    Reaches step (request (memory d t (true :: v)) (blocked (n+1) 1 bs))
      (send true (memory d (t+1) (v ++ [true])) (ready (n+1) bs)) := by
  have hs := scan_encode d true v hw
  refine (hs.sweep _ _).trans ?_
  exact ((unblock (n+1) 0 bs _).tail (hs.finish _ _)).to_reflTransGen

end UTMs.Grill13

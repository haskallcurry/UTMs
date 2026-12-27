module

public import UTMs.Binary14.Result.Universal

/-!
# Reaching the first source boundary from the leftmost cell

The leftmost start and the delimiter start meet just before the program
reader turns right. Any later delimiter with a larger gap occurs after
that meeting. During the initial scan the left half tape is too short
to be the next program boundary.
-/

@[expose] public section

namespace UTMs.Binary14.Observe

open List State StateTransition Result Counter

variable {a b d : Config}

/-- A deterministic run to d can skip a known prefix that avoids d. -/
private theorem skip (hab : step a = some b) (ha : a ≠ d) (h : Reaches step a d) :
    Reaches step b d := by
  obtain ⟨c, hc, hr⟩ := h.cases_head.resolve_left ha
  have he : b = c := Option.some.inj (hab.symm.trans hc)
  exact he.symm ▸ hr

private theorem past_pair (p : Bool) (l r : List Bool) (hs : d.state = L)
    (hz : d.tape.read = false) (hl : l.length + 2 ≤ d.tape.left.length)
    (h : Reaches step (back L (p :: true :: l) r) d) :
    Reaches step (back L l (true :: p :: r)) d := by
  have hn : back L (p :: true :: l) r ≠ d := by
    intro he
    rw [← he] at hl
    change l.length + 2 ≤ l.length + 1 at hl
    omega
  cases p
  · exact skip (a := back M (true :: l) (false :: r)) rfl
      (by intro he; rw [← he] at hs; cases hs) (skip rfl hn h)
  · exact skip (a := back L (true :: l) (true :: r)) rfl
      (by intro he; rw [← he] at hz; cases hz) (skip rfl hn h)

private theorem past_pairs (u l r : List Bool) (hs : d.state = L)
    (hz : d.tape.read = false) (hl : (pairs u).length + l.length ≤ d.tape.left.length)
    (h : Reaches step (back L ((pairs u).reverse ++ l) r) d) :
    Reaches step (back L l (pairs u ++ r)) d := by
  induction u generalizing l with
  | nil => exact h
  | cons p u ih =>
    rw [show pairs (p :: u) = [true, p] ++ pairs u from rfl, length_append] at hl
    rw [show pairs (p :: u) = [true, p] ++ pairs u from rfl, reverse_append,
      append_assoc] at h
    simp only [length_cons, length_nil] at hl
    have hu := ih _ (by simp; omega) h
    exact past_pair p _ _ hs hz (by omega) hu

private theorem past_delimiter (p : Bool) (l r : List Bool)
    (hs : d.state = L) (hz : d.tape.read = false)
    (hn : back L (false :: p :: true :: l) r ≠ d)
    (h : Reaches step (back L (false :: p :: true :: l) r) d) :
    Reaches step (back L l (true :: p :: false :: r)) d := by
  have h₁ := skip (b := back M (p :: true :: l) (false :: r)) rfl hn h
  cases p
  · have h₂ := skip (b := back Y (true :: l) (true :: false :: r)) rfl
      (by intro he; rw [← he] at hs; cases hs) h₁
    have h₃ := skip (b := back F (true :: true :: l) (false :: r)) rfl
      (by intro he; rw [← he] at hs; cases hs) h₂
    have h₄ := skip (b := back C (true :: l) (false :: false :: r)) rfl
      (by intro he; rw [← he] at hs; cases hs) h₃
    exact skip rfl (by intro he; rw [← he] at hs; cases hs) h₄
  · have h₂ := skip (b := back L (true :: l) (true :: false :: r)) rfl
      (by intro he; rw [← he] at hs; cases hs) h₁
    exact skip rfl (by intro he; rw [← he] at hz; cases hz) h₂

theorem from_left (u r : List Bool) (hu : u ≠ []) (hs : d.state = L)
    (hz : d.tape.read = false) (hl : (pairs u).length + 1 ≤ d.tape.left.length)
    (hn : back L (memory u) r ≠ d) (h : Reaches step (back L (memory u) r) d) :
    Reaches₁ step (Binary.input L (pairs u ++ false :: r)) d := by
  have hi : step (Binary.input L (pairs u ++ false :: r)) =
      some (back L [false] (pairs u ++ false :: r)) := by
    obtain ⟨_, _, he⟩ := exists_cons_of_ne_nil hu
    rw [he]; rfl
  refine Relation.TransGen.trans_left (.single hi) ?_
  obtain ⟨p, vs, he⟩ := exists_cons_of_ne_nil (show u.reverse ≠ [] by simpa)
  have he' : u = vs.reverse ++ [p] := by simpa using congrArg List.reverse he
  rw [he', pairs_append, length_append] at hl
  rw [he', memory, pairs_append, reverse_append, append_assoc] at hn h
  rw [he', pairs_append, append_assoc]
  apply past_pairs _ _ _ hs hz (by simp; omega)
  exact past_delimiter p _ _ hs hz hn h

end UTMs.Binary14.Observe

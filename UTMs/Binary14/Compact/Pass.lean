module

public import UTMs.Binary14.Compact.Controller

/-!
# Checking the five passes

The finite control paths below are checked by reduction. The children
and their letters remain symbolic throughout.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List

variable {α : Type}

def pass (T : Rules α) : ℕ → List α → ℕ × List α
  | q, [] => (q, [])
  | q, x :: xs =>
    let r := pass T (advance q (T.move x)) xs
    (r.1, T.out x q ++ r.2)

variable {T : Rules α} {q r s : ℕ} {u v w z : List α}

theorem pass_append (h : pass T q u = (r,v)) (g : pass T r w = (s,z)) :
    pass T q (u ++ w) = (s,v ++ z) := by
  induction u generalizing q v with
  | nil =>
    cases h
    exact g
  | cons x u ih =>
    rw [pass] at h
    cases he : pass T (advance q (T.move x)) u with
    | mk r' v' =>
      rw [he] at h
      cases h
      rw [cons_append, pass, ih he, append_assoc]

theorem pass_run (h : pass T q u = (r,v)) (xs : List α) :
    runFor T.tick u.length ⟨q,u ++ xs⟩ = some ⟨r,xs ++ v⟩ := by
  induction u generalizing q v xs with
  | nil => cases h; rw [append_nil]; rfl
  | cons x u ih =>
    rw [pass] at h
    cases he : pass T (advance q (T.move x)) u with
    | mk r' v' =>
      rw [he] at h
      cases h
      rw [length_cons, cons_append, runFor, Rules.tick, Option.bind_some, append_assoc,
        ← append_assoc xs]
      exact ih he _

theorem pass_turn (h : pass T q u = (r,v)) :
    runFor T.tick u.length ⟨q,u⟩ = some ⟨r,v⟩ := by
  simpa only [append_nil, nil_append] using pass_run h []

open Atom
open Result (Entry leftChild rightChild)

variable (G : Genera.Grammar α) (mark : α → Bool) [DecidableEq α]

theorem write_cell (x : α) (i : Fin 21) :
    write G mark (cell x i) = send x (x == G.stop) (fun p => leftChild G mark p x)
      (fun p => rightChild G p x) i := by
  funext q t
  rfl

theorem pass_first (e : Entry α) (p : Bool) (hn : e.letter ≠ G.stop) :
    pass (rules G mark) (phase p) (first e) = (phase p, second e) := by
  rcases e with ⟨x, b, m⟩
  have he : (x == G.stop) = false := beq_eq_false_iff_ne.mpr hn
  cases b <;> cases m <;> cases p <;>
    simp only [first, second, Bool.false_eq_true, ↓reduceIte, pass, Rules.out,
      rules, move, write_cell, he] <;> rfl'

theorem pass_second (e : Entry α) (p : Bool) :
    pass (rules G mark) (phase p) (second e) = (phase p, third e.letter) := by
  rcases e with ⟨x, b, m⟩
  cases b <;> cases p <;> rfl'

theorem pass_third (x : α) (p : Bool) :
    pass (rules G mark) (phase p) (third x) = (phase p, fourth x) := by
  cases p <;> rfl'

theorem pass_fourth (x : α) (p : Bool) :
    pass (rules G mark) (phase p) (fourth x) = (phase p, fifth x) := by
  cases p <;> rfl'

set_option maxHeartbeats 800000 in
theorem pass_fifth (x : α) (p : Bool) :
    pass (rules G mark) (phase p) (fifth x) =
      (phase (p ^^ G.width x), first (leftChild G mark p x) ++ first (rightChild G p x)) := by
  cases p <;> cases hw : G.width x <;>
    simp only [fifth, pass, Rules.out, rules, move, write_cell, leftChild, rightChild, hw] <;> rfl'

end UTMs.Binary14.Compact

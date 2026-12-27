module

public import UTMs.FourFive.Program

/-!
# Four gate operations

At rest the gate is a high digit. A rightward crossing raises the low
digits on either side. The return in A toggles every passed cell.
The open append needs at least one cell beyond the gate.
-/

@[expose] public section

namespace UTMs.FourFive

open State Sym List StateTransition

def line (g : ℕ) (b : Bool) (w : Bits) : List Sym :=
  replicate (g+1) (low false) ++ high b :: w.map low

def Trip (q : State) (u v : List Sym) : Prop :=
  ∀ l, Reaches step (fwd q l u) (back l v)

theorem Trip.wrap {q : State} {u v : List Sym} (h : Trip q u v) (x : Bool)
    (hq : q = B ∨ q = D) : Trip q (low x :: u) (low x :: v) := by
  intro l
  refine .head (b := fwd q (high x :: l) u) ?_ ((h _).tail ?_)
  · rcases hq with rfl | rfl <;> rfl
  · rfl

theorem Trip.gap {q : State} {u v : List Sym} (h : Trip q u v) (g : ℕ)
    (hq : q = B ∨ q = D) :
    Trip (if q = B then B else C) (replicate (g+1) (low false) ++ u)
      (replicate (g+1) (low false) ++ v) := by
  have hh (n : ℕ) : Trip q (replicate n (low false) ++ u)
      (replicate n (low false) ++ v) := by
    induction n with
    | zero => exact h
    | succ n ih => rw [replicate_succ]; exact ih.wrap false hq
  intro l
  rw [replicate_succ, cons_append, cons_append]
  refine .head (b := fwd q (high false :: l) _) ?_ ((hh g _).tail ?_)
  · rcases hq with rfl | rfl <;> rfl
  · rfl

theorem append_end (b : Bool) (w : Bits) :
    Trip (if b then D else B) (w.map low) ((w ++ [!b]).map low) := by
  induction w with
  | nil => intro l; cases b <;> exact .single rfl
  | cons x w h => exact h.wrap x (by cases b <;> simp)

theorem closed_push (g : ℕ) (w : Bits) :
    Trip B (line g false w) (line g false (w ++ [true])) := by
  apply Trip.gap (q := B) _ g (.inl rfl)
  intro l
  exact .head rfl ((append_end false w (low false :: l)).tail rfl)

theorem open_push (g : ℕ) (w : Bits) (h : w ≠ []) :
    Trip B (line g true w) (line g true (w ++ [false])) := by
  obtain ⟨x, xs, rfl⟩ := exists_cons_of_ne_nil h
  apply Trip.gap (q := B) _ g (.inl rfl)
  intro l
  exact .head rfl (.head rfl (((append_end true xs (high x :: low true :: l)).tail rfl).tail rfl))

theorem push (g : ℕ) (b : Bool) (w : Bits) (h : b = true → w ≠ []) :
    Trip B (line g b w) (line g b (w ++ [!b])) := by
  cases b
  · exact closed_push g w
  · exact open_push g w (h rfl)

theorem close (g : ℕ) (w : Bits) :
    Trip C (line g true w) (line g false w) := by
  apply Trip.gap (q := D) _ g (.inr rfl)
  intro l
  exact .single rfl

theorem pop (g : ℕ) (x : Bool) (w : Bits) :
    Trip C (line g false (x :: w)) (line (g+1) x w) := by
  unfold line
  rw [replicate_succ' (n := g+1), append_assoc]
  apply Trip.gap (q := D) _ g (.inr rfl)
  intro l
  exact .head rfl (.head rfl (.single rfl))

def rest (d : ℕ) (p : Bits) (g : ℕ) (b : Bool) (w : Bits) := home d p (line g b w)

theorem Trip.execute {b : Bool} {bs : Bits} {u v : List Sym}
    (h : Trip (carry b) u v) {d : ℕ} (hl : (b :: bs).length = 2^d)
    (hok : cut (Grill13.encode d (b :: bs)) ≠ none) :
    cut (Grill13.encode d (bs ++ [b])) ≠ none ∧
    Reaches₁ step (home d (b :: bs) u) (home d (bs ++ [b]) v) := by
  obtain ⟨he,hr⟩ := command hl hok u
  exact ⟨he, hr.trans_left ((h _).trans (restore d _ _))⟩

end UTMs.FourFive

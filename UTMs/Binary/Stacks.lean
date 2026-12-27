module

public import UTMs.Binary.Grammar

/-!
# Unary stack arithmetic

A constant-width-zero production is repeated unchanged. A width-one
production alternates between deleting a cell and keeping one. On a
stack of length `2n+b` this leaves `n` cells and phase `b`.
-/

@[expose] public section

namespace UTMs.Binary

open List Genera Letter Kind

variable {Q : Type} (M : Machine Q)

/-- A calculation on the generation with dummy symbols erased. -/
structure Produces (p : Bool) (xs ys : List (Letter Q)) (q : Bool) : Prop where
  out : expand M p xs = ys
  phase : advance (grammar M) p xs = q

namespace Produces

variable {M} {p q r : Bool} {u v w x : List (Letter Q)}

theorem nil : Produces M p [] [] p := ⟨rfl, rfl⟩

theorem single {a : Letter Q} (ho : output M p a = v) (hw : (p ^^ width M a) = q) :
    Produces M p [a] v q := ⟨by rw [expand, ho, expand, append_nil], hw⟩

theorem append (hu : Produces M p u v q) (hw : Produces M q w x r) :
    Produces M p (u ++ w) (v ++ x) r :=
  ⟨by rw [expand_append, hu.phase, hu.out, hw.out],
   by rw [advance_append, hu.phase, hw.phase]⟩

theorem repeat_cells {a b : Letter Q} {k : ℕ} (h : Produces M p [a] (replicate k b) p)
    (n : ℕ) : Produces M p (replicate n a) (replicate (k*n) b) p := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact .nil
  | succ n ih =>
    rw [replicate_succ, Nat.mul_succ, Nat.add_comm (k*n), replicate_add]
    exact h.append ih

theorem copy_cells {a b : Letter Q} (h : Produces M p [a] [b] p) (n : ℕ) :
    Produces M p (replicate n a) (replicate n b) p := by
  simpa only [Nat.one_mul] using repeat_cells (k := 1) (b := b) h n

theorem erase_cells {a : Letter Q} (h : Produces M p [a] [] p) (n : ℕ) :
    Produces M p (replicate n a) [] p := by
  simpa only [Nat.zero_mul, replicate_zero] using repeat_cells (k := 0) (b := a) h n

theorem pop {a b : Letter Q} (h₀ : Produces M false [a] [] true)
    (h₁ : Produces M true [a] [b] false) (bs : List Bool) :
    Produces M false (replicate (number bs) a) (replicate (number bs.tail) b) (bs.headD false) := by
  have even (n : ℕ) : Produces M false (replicate (2*n) a) (replicate n b) false := by
    induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [Nat.mul_succ, replicate_succ, replicate_succ, replicate_succ]
      exact h₀.append (h₁.append ih)
  match bs with
  | [] => exact .nil
  | false :: bs => exact even (number bs)
  | true :: bs =>
    change Produces _ _ (replicate (2*number bs+1) _) (replicate (number bs) _) true
    rw [replicate_succ']
    simpa only [append_nil] using (even (number bs)).append h₀

end Produces

/-- A header, the left stack, the right stack and a trailer. -/
def cells (tag : Kind → Letter Q) (t : Tape Bool) :=
  [tag header] ++ replicate (number t.left) (tag L) ++
    replicate (number t.right) (tag R) ++ [tag trailer]

def initial (c : Config Q) := cells (main c.state c.tape.read) c.tape
def middle (c : Config Q) := cells (broadcast c.state) c.tape
def finalWord (c : Config Q) := cells (reset c.state c.tape.read) c.tape

theorem first_right (q q' : Q) (u w : Bool) (l r : List Bool)
    (h : M.table q u = some ⟨w, .right, q'⟩) :
    Produces M false (cells (main q u) ⟨l, u, r⟩)
      (cells (broadcast q') (Tape.atRight false (w :: l) r)) (r.headD false) := by
  have head : Produces M false [main q u header]
      ([broadcast q' header] ++ replicate w.toNat (broadcast q' L)) false := by
    apply Produces.single <;> simp only [output, width, h] <;> cases w <;> rfl
  have double : Produces M false [main q u L] (replicate 2 (broadcast q' L)) false := by
    apply Produces.single <;> simp only [output, width, h] <;> rfl
  have h₀ : Produces M false [main q u R] [] true := by
    apply Produces.single <;> simp only [output, width, h] <;> rfl
  have h₁ : Produces M true [main q u R] [broadcast q' R] false := by
    apply Produces.single <;> simp only [output, width, h] <;> rfl
  have tail : Produces M (r.headD false) [main q u trailer]
      [broadcast q' trailer] (r.headD false) := by
    apply Produces.single <;> simp only [output, width, h] <;> cases r.headD false <;> rfl
  have all := ((head.append (double.repeat_cells (number l))).append (h₀.pop h₁ r)).append tail
  simpa only [cells, Tape.atRight, number, Nat.add_comm (2 * number l), replicate_add,
    append_assoc] using all

theorem first_left (q q' : Q) (u w : Bool) (l r : List Bool)
    (h : M.table q u = some ⟨w, .left, q'⟩) :
    Produces M false (cells (main q u) ⟨l, u, r⟩)
      (cells (broadcast q') (Tape.atLeft false l (w :: r))) (l.headD false) := by
  have head : Produces M false [main q u header] [broadcast q' header] false := by
    apply Produces.single <;> simp only [output, width, h] <;> rfl
  have h₀ : Produces M false [main q u L] [] true := by
    apply Produces.single <;> simp only [output, width, h] <;> rfl
  have h₁ : Produces M true [main q u L] [broadcast q' L] false := by
    apply Produces.single <;> simp only [output, width, h] <;> rfl
  have double : Produces M (l.headD false) [main q u R]
      (replicate 2 (broadcast q' R)) (l.headD false) := by
    apply Produces.single <;> simp only [output, width, h] <;> cases l.headD false <;> rfl
  have tail : Produces M (l.headD false) [main q u trailer]
      (replicate w.toNat (broadcast q' R) ++ [broadcast q' trailer]) (l.headD false) := by
    apply Produces.single <;> simp only [output, width, h] <;> cases w <;> cases l.headD false <;> rfl
  have all := ((head.append (h₀.pop h₁ l)).append (double.repeat_cells (number r))).append tail
  simpa only [cells, Tape.atLeft, number, replicate_add, append_assoc] using all

theorem first_generation {c c' : Config Q} (h : M.step c = some c') :
    Produces M false (initial c) (middle c') c'.tape.read := by
  rcases c with ⟨q, l, u, r⟩
  obtain ⟨⟨w, d, q'⟩, hi, rfl⟩ := Option.map_eq_some_iff.mp h
  cases d
  · exact first_left M q q' u w l r hi
  · exact first_right M q q' u w l r hi

end UTMs.Binary

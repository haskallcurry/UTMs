module

public import UTMs.FourFive.Machine
public import UTMs.Grill13.Encoder

/-!
# Starting the XOR sweep with carry one

The first one of a nonzero register survives a prefix XOR. Omit
everything through that one, including the one itself. Its contribution
to the remaining sweep is exactly the initial state C.
-/

@[expose] public section

namespace UTMs.FourFive

open State Sym Grill13 List StateTransition

abbrev Bits := List Bool

def carry (b : Bool) := if b then C else B

/-- Feed in a bit from the usual register. None means no one seen yet. -/
def feed : Option Bits → Bool → Option Bits
  | none, false => none
  | none, true => some []
  | some xs, b => some (xs ++ [b])

def cut (u : Bits) := u.foldl feed none

theorem cut_snoc (u : Bits) (b : Bool) : cut (u ++ [b]) = feed (cut u) b := by
  simp [cut]

def register (d : ℕ) (p : Bits) := (cut (encode d p)).getD []

def pass (u v : Bits) (b : Bool) : Prop :=
  ∀ l r, Reaches step (fwd C l (u.map high ++ r))
    (fwd (carry b) ((v.map low).reverse ++ l) r)

theorem pass_snoc {u v : Bits} {b : Bool} (h : pass u v b) (c : Bool) :
    pass (u ++ [b ^^ c]) (v ++ [c]) c := by
  intro l r
  simp only [map_append, map_singleton, append_assoc, reverse_append, reverse_singleton]
  refine (h _ _).trans (.single ?_)
  cases b <;> cases c <;> rfl

theorem scan_cut {u v : Bits} {b : Bool} (h : Scan u v b) :
    (cut u = none ∧ cut v = none ∧ b = false) ∨
    ∃ x y, cut u = some x ∧ cut v = some y ∧ pass x y b := by
  induction h with
  | nil => exact .inl ⟨rfl,rfl,rfl⟩
  | snoc _ c ih =>
    rw [cut_snoc, cut_snoc]
    rcases ih with ⟨hu,hv,rfl⟩ | ⟨x,y,hu,hv,he⟩
    · rw [hu,hv]
      cases c
      · exact .inl ⟨rfl,rfl,rfl⟩
      · exact .inr ⟨[],[],rfl,rfl,fun _ _ => .refl⟩
    · rw [hu,hv]
      exact .inr ⟨_,_,rfl,rfl,pass_snoc he c⟩

theorem can_read {d : ℕ} {u : Bits} (h : (true :: u).length = 2^d) :
    cut (encode d (true :: u)) ≠ none := by
  rcases scan_cut (scan_encode d true u h) with ⟨_,_,hh⟩ | ⟨_,_,he,_⟩
  · cases hh
  · rw [he]; exact nofun

def home (d : ℕ) (p : Bits) (r : List Sym) := start ((register d p).map high ++ r)

def saved (d : ℕ) (p : Bits) := ((register d p).map low).reverse ++ [blank]

theorem command {d : ℕ} {b : Bool} {bs : Bits}
    (h : (b :: bs).length = 2^d) (ok : cut (encode d (b :: bs)) ≠ none) (r : List Sym) :
    cut (encode d (bs ++ [b])) ≠ none ∧
    Reaches₁ step (home d (b :: bs) r) (fwd (carry b) (saved d (bs ++ [b])) r) := by
  rcases scan_cut (scan_encode d b bs h) with ⟨hu,_⟩ | ⟨x,y,hu,hv,hp⟩
  · contradiction
  refine ⟨by rw [hv]; exact nofun, ?_⟩
  unfold home register saved
  simp only [register, hu, hv, Option.getD_some]
  exact Relation.TransGen.trans_left (.single rfl) (hp [blank] r)

theorem return_reg (u : Bits) (l r : List Sym) :
    Reaches step (back ((u.map low).reverse ++ l) r) (back l (u.map high ++ r)) := by
  induction u using reverseRecOn generalizing r with
  | nil => exact .refl
  | append_singleton xs x ih =>
    simp only [map_append, map_singleton, reverse_append, reverse_singleton, append_assoc]
    exact .head rfl (ih _)

theorem restore (d : ℕ) (p : Bits) (r : List Sym) :
    Reaches step (back (saved d p) r) (home d p r) :=
  return_reg _ [blank] _

end UTMs.FourFive

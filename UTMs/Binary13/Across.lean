module

public import UTMs.Binary13.Device

/-!
# Calculating with rows of packets

An Across derivation keeps track of the two displacements at both
ends. It can describe an empty row. A nonempty one runs for a
strictly positive number of physical instructions.
-/

@[expose] public section

namespace UTMs.Binary13

open List

variable {A E : Type} {f : Rule A E}

inductive Across (D : Device f) :
    Bool → Option E → List (Cell A E) → Bool → Option E → List (Cell A E) → Prop
  | nil {b e} : Across D b e [] b e []
  | change {x b e e'} : Across D b e [.normal x e e'] b e' [f x b e]
  | same {x b e} : Across D b e [plain x] b e [f x b e]
  | half : Across D false none (replicate D.r .grow)
      true none (replicate D.r (plain .blank))
  | wrap : Across D true none (replicate D.r .grow)
      false none (replicate D.r (plain .blank) ++ [plain .pad])
  | append {a b c e g h xs ys us vs} :
      Across D a e xs b g us → Across D b g ys c h vs →
        Across D a e (xs ++ ys) c h (us ++ vs)

namespace Across

variable {D : Device f} {a b c : Bool} {e g h : Option E} {xs ys us vs : List (Cell A E)}

theorem sound (p : Across D a e xs b g us) :
    (xs = [] ∧ us = [] ∧ a = b ∧ e = g) ∨
      D.period.Flow (D.offset a e) (D.write xs) (D.offset b g) (D.write us) := by
  induction p with
  | nil => exact .inl ⟨rfl,rfl,rfl,rfl⟩
  | change =>
    right
    simp only [Device.write_cons,Device.write_nil,append_nil]
    exact D.shift _ _ _ _
  | same =>
    right
    simp only [Device.write_cons,Device.write_nil,append_nil]
    exact D.steady _ _ _
  | half => right; rw [D.zero,D.half,D.write_replicate,D.write_replicate]; exact D.grow.half
  | wrap =>
    right
    simp only [D.zero,D.half,D.write_append,D.write_replicate,D.write_cons,D.write_nil,append_nil]
    exact D.grow.second
  | append _ _ ih ig =>
    rcases ih with ⟨rfl,rfl,rfl,rfl⟩ | ih
    · exact ig
    rcases ig with ⟨rfl,rfl,rfl,rfl⟩ | ig
    · rw [append_nil,append_nil]; exact .inr ih
    · rw [D.write_append,D.write_append]; exact .inr (ih.append ig)

theorem row (p : Across D a e xs b g us) (hn : xs ≠ []) :
    D.period.Row (D.offset a e) (D.write xs) (D.offset b g) (D.write us) :=
  (p.sound.resolve_left (fun h => hn h.1)).row

theorem whole (D : Device f) :
    Across D false none (replicate (2*D.r) .grow) false none
      (replicate (2*D.r) (plain .blank) ++ [plain .pad]) := by
  rw [Nat.two_mul,replicate_add,replicate_add,append_assoc]
  exact Across.half.append .wrap

theorem many (D : Device f) (b : Bool) (e : Option E) (x : Face A) (n : ℕ) :
    Across D b e (replicate n (plain x)) b e (replicate n (f x b e)) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [replicate_succ,replicate_succ]
    exact Across.same.append ih

theorem cons {x : Face A} (p : Across D b g xs c h us) :
    Across D b e (.normal x e g :: xs) c h (f x b e :: us) :=
  Across.change.append p

theorem head {x : Face A} (p : Across D b g xs c h us) :
    Across D b g (plain x :: xs) c h (f x b g :: us) :=
  Across.same.append p

theorem normal (x : Face A) (b : Bool) (e : Option E) :
    Across D b e [plain x] b e [f x b e] := .same

theorem shift (x : Face A) (b : Bool) (e e' : Option E) :
    Across D b e [.normal x e e'] b e' [f x b e] := .change

theorem steady (D : Device f) (b : Bool) (e : Option E) (xs : List (Face A)) :
    Across D b e (xs.map plain) b e (xs.map (fun x => f x b e)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact ih.head

end Across

end UTMs.Binary13

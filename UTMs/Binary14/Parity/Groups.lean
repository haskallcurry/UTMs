module

public import UTMs.Binary14.Parity.Rules

/-!
# Four to eight slots per letter

Check one pass on one group, keeping the input letters and the
arbitrary local rule symbolic. A temporary fifth slot records a wrap.
-/

@[expose] public section

namespace UTMs.Binary14.Parity.Gate

open Slot Position
open Compact (phase pass Rules)

variable {α : Type}

def start (x : α) : List (Slot α) := [live x (.scan 0),live x (.scan 1),live x (.scan 2),live x (.scan 3)]

def wider (f : Fin 5 → Slot α) (wide : Bool) : List (Slot α) :=
  [f 0,f 1,f 2,f 3] ++ if wide then [f 4] else []

def larger (f : Fin 7 → Slot α) (k : ℕ) : List (Slot α) :=
  [f 0,f 1,f 2,f 3] ++ match k with
    | 0 => []
    | 1 => [f 4]
    | 2 => [f 4,f 5]
    | _ => [f 4,f 5,f 6]

def charge (b : Bool) : List (Slot α) := [drain b, drain false, drain false, drain false]

variable (G : Gate α)

def held (x : α) (b : Bool) :=
  wider (fun i => live x (.wait b i)) (over b (G.signal x))

def marked (x : α) (b p : Bool) :=
  wider (fun i => live x (.trim b p i)) (over b (G.signal x))

def group (x : α) (b p : Bool) (k : Fin 4) :=
  match G.emit x b p with
  | .finish d => charge d
  | .one _ => larger (fun i => live x (.grow b p k i)) 0
  | .two _ _ => larger (fun i => live x (.grow b p k i)) k.val

variable [DecidableEq α]

theorem pass_start (x : α) (b : Bool) :
    pass G.rules (phase b) (start x) = (phase (b ^^ G.signal x),G.held x b) := by
  cases b <;> cases h : G.signal x <;>
    simp only [start,held,pass,Rules.out,rules,move,write,h] <;> rfl'

theorem pass_held (x : α) (b p : Bool) :
    pass G.rules (phase p) (G.held x b) = (phase p,G.marked x b p) := by
  cases b <;> cases p <;> cases h : G.signal x <;>
    simp only [held,marked,h] <;> rfl'

omit [DecidableEq α] in
theorem group_zero (x : α) (b p : Bool) :
    G.group x b p 0 = [dispatch x (G.emit x b p) b p 0, dispatch x (G.emit x b p) b p 1,
      dispatch x (G.emit x b p) b p 2, dispatch x (G.emit x b p) b p 3] := by
  unfold group
  cases G.emit x b p <;> try rfl
  rename_i d
  cases d <;> rfl

theorem pass_marked (x : α) (b p : Bool) :
    pass G.rules (phase p) (G.marked x b p) = (phase p,G.group x b p 0) := by
  rw [group_zero]
  cases b <;> cases p <;> cases h : G.signal x <;>
    simp only [marked,wider,over,h,Bool.and_true,Bool.and_false,Bool.false_eq_true,
      ↓reduceIte,List.cons_append,List.nil_append,pass,Rules.out,rules,move,write] <;> rfl'

end UTMs.Binary14.Parity.Gate

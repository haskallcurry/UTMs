module

public import UTMs.Binary14.Parity.Groups

/-!
# Four growth passes

A letter with two children expands from four slots to eight over four
sweeps. Each such sweep advances the counter by exactly four, leaving
the parity available at the start of the next group.
-/

@[expose] public section

namespace UTMs.Binary14.Parity.Gate

open Slot Position List
open Compact (phase pass Rules)

variable {α : Type} (G : Gate α)

def liveOut (x : α) (b p : Bool) : Prop := G.emit x b p ≠ .finish false ∧ G.emit x b p ≠ .finish true

def grown (x : α) (b p : Bool) (k : Fin 4) :=
  if h : k.val+1 < 4 then G.group x b p ⟨k.val+1,h⟩
  else (G.emit x b p).letters.flatMap start

variable [DecidableEq α]

theorem move_grow (x : α) (b p : Bool) (k : Fin 4) (i : Fin 7) :
    G.rules.move (live x (.grow b p k i)) =
      if (G.emit x b p).split && decide (i.val < 4) then .up else .same := rfl

theorem write_grow (x : α) (b p : Bool) (k : Fin 4) (i : Fin 7) (q : ℕ) :
    G.rules.write (live x (.grow b p k i)) q = expand x (G.emit x b p) b p k i := rfl

set_option maxHeartbeats 1600000 in
theorem pass_grow (x : α) (b p : Bool) (k : Fin 4) (h : G.liveOut x b p) :
    pass G.rules (phase p) (G.group x b p k) = (phase p,G.grown x b p k) := by
  rcases k with ⟨_ | _ | _ | _ | i,hk⟩
  all_goals try omega
  all_goals
    cases he : G.emit x b p with
    | finish d => cases d <;> simp [liveOut,he] at h
    | one | two =>
      cases p <;>
        simp only [group,grown,larger,he,cons_append,nil_append,pass,Rules.out,
          move_grow,write_grow] <;> rfl'

end UTMs.Binary14.Parity.Gate

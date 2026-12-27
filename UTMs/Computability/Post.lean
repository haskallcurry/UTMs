module

public import Mathlib.Computability.TuringMachine.PostTuringMachine
public import Mathlib.Data.Fintype.Prod
public import UTMs.Binary.Basic

/-!
# From Mathlib's binary Post machines

A move rewrites the scanned symbol unchanged. For a stationary write we
move right and then left in a temporary state. Mathlib allows the label type
to be infinite, so we restrict labels to a finite supporting set.
-/

@[expose] public section

namespace UTMs.Binary.Post

open Turing StateTransition

/-- Forget explicit trailing blanks in the two finite lists. -/
def view (t : UTMs.Tape Bool) : Turing.Tape Bool :=
  ⟨t.read, ListBlank.mk t.left, ListBlank.mk t.right⟩

theorem view_left (t : UTMs.Tape Bool) (b : Bool) :
    view (t.move false b .left) = ((view t).write b).move .left := by
  rcases t with ⟨l, a, r⟩
  cases l <;> rfl

theorem view_right (t : UTMs.Tape Bool) (b : Bool) :
    view (t.move false b .right) = ((view t).write b).move .right := by
  rcases t with ⟨l, a, r⟩
  cases r <;> rfl

variable {Λ : Type} [Inhabited Λ] {S : Finset Λ} {P : TM0.Machine Bool Λ}

/-- The extra bit tells the machine to return left after a stationary write. -/
abbrev State (S : Finset Λ) := Bool × ↥S

def action (q' : ↥S) (b : Bool) : TM0.Stmt Bool → Action (State S)
  | .move .left => ⟨b, .left, false, q'⟩
  | .move .right => ⟨b, .right, false, q'⟩
  | .write w => ⟨w, .right, true, q'⟩

variable (h : TM0.Supports P ↑S)

def table : State S → Bool → Option (Action (State S))
  | (true, q), b => some ⟨b, .left, false, q⟩
  | (false, q), b =>
    (P q b).pmap (p := fun s => s.1 ∈ S)
      (fun s hs => action ⟨s.1, hs⟩ b s.2)
      (fun _ hs => h.2 hs q.property)

noncomputable def machine : Binary.Machine (State S) where
  states := Finset.univ.toList
  covers _ := Finset.mem_toList.mpr (Finset.mem_univ _)
  table := table h

def entry : State S := (false, ⟨default, h.1⟩)

inductive Represents (S : Finset Λ) : TM0.Cfg Bool Λ → Config (State S) → Prop
  | normal (q : ↥S) (t : UTMs.Tape Bool) : Represents S ⟨q.val, view t⟩ ⟨(false, q), t⟩

theorem simulates : Simulates (TM0.step P) (machine h).step (Represents S) where
  step := by
    rintro _ _ c ⟨q, t⟩ hc
    obtain ⟨⟨l, stmt⟩, hl, rfl⟩ := Option.map_eq_some_iff.mp hc
    let l' : ↥S := ⟨l, h.2 hl q.property⟩
    have step₁ : (machine h).step ⟨(false, q), t⟩ = some (execute t (action l' t.read stmt)) :=
      by
        apply Option.map_eq_some_iff.mpr
        refine ⟨action l' t.read stmt, ?_, rfl⟩
        simp only [Machine.fetch, machine, table, Option.pmap_eq_some_iff]
        exact ⟨(l, stmt), l'.property, hl, rfl⟩
    cases stmt with
    | move d =>
      cases d
      · refine ⟨_, ?_, .single step₁⟩
        have hr := Represents.normal l' (t.move false t.read .left)
        rw [view_left, show (view t).write t.read = view t from rfl] at hr
        exact hr
      · refine ⟨_, ?_, .single step₁⟩
        have hr := Represents.normal l' (t.move false t.read .right)
        rw [view_right, show (view t).write t.read = view t from rfl] at hr
        exact hr
    | write w =>
      let u := t.move false w .right
      have hr := Represents.normal l' (u.move false u.read .left)
      rw [view_left, show (view u).write u.read = view u from rfl] at hr
      unfold u at hr
      rw [view_right, Turing.Tape.move_right_left] at hr
      exact ⟨_, hr, .head step₁ (.single rfl)⟩
  stop := by
    rintro _ _ ⟨q, t⟩ hc
    apply halts_now
    simp only [Machine.step, Machine.fetch, machine, table, Option.map_eq_none_iff,
      Option.pmap_eq_none_iff]
    exact Option.map_eq_none_iff.mp hc

theorem correct (w : List Bool) :
    Halts (machine h).step (input (entry h) w) ↔ (TM0.eval P w).Dom := by
  apply (simulates h).halts_iff (a := TM0.init w)
  have he : Turing.Tape.mk₁ w = view (UTMs.Tape.atRight false [] w) := by cases w <;> rfl
  rw [TM0.init, he]
  exact .normal ⟨default, h.1⟩ _

end UTMs.Binary.Post

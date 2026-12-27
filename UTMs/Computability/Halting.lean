module

public import Mathlib.Computability.RE
public import Mathlib.Basic.Finite.Prod
public import UTMs.Machine

/-!
# The halting predicate of a finite machine is recursively enumerable

This argument also covers arbitrary initial tapes outside a compiler's image.
-/

@[expose] public section

namespace UTMs

open Primrec

theorem halts_re {α : Type} [Primcodable α] {f : α → Option α} (hf : Primrec f) :
    REPred (Halts f) := by
  let body := fun a => (f a).elim (Sum.inl a) Sum.inr
  have hb : Primrec body := by
    refine (Primrec.option_casesOn hf sumInl (sumInr.comp snd).to₂).of_eq ?_
    intro a
    unfold body
    cases f a <;> rfl
  exact (Partrec.fix hb.to_comp.partrec).dom_re

namespace Cfg

variable {Γ Q : Type}

/-- Encode a finite tape and control by the product of their components. -/
def components : Cfg Γ Q ≃ Q × List Γ × Γ × List Γ where
  toFun c := (c.state, c.tape.left, c.tape.read, c.tape.right)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable [Primcodable Γ] [Primcodable Q]

instance : Primcodable (Cfg Γ Q) := Primcodable.ofEquiv _ components

theorem primrec_components : Primrec (components (Γ := Γ) (Q := Q)) :=
  Primrec.of_equiv (e := components)

theorem primrec_mk {α : Type} [Primcodable α] {q : α → Q} {l r : α → List Γ} {z : α → Γ}
    (hq : Primrec q) (hl : Primrec l) (hz : Primrec z) (hr : Primrec r) :
    Primrec fun x => (⟨q x, l x, z x, r x⟩ : Cfg Γ Q) :=
  (Primrec.of_equiv_symm (e := components)).comp (hq.pair (hl.pair (hz.pair hr)))

end Cfg

namespace Machine

variable {Γ Q : Type} [Primcodable Γ] [Primcodable Q] [Finite Γ] [Finite Q]

omit [Finite Γ] in
private theorem headD_primrec (d : Γ) : Primrec (fun l : List Γ => l.headD d) :=
  (option_getD.comp list_head? (const d)).of_eq fun _ => List.headD_eq_head?_getD.symm

/-- Finite table lookup and updating a zipper are primitive recursive. -/
theorem step_primrec (M : Machine Γ Q) : Primrec M.step := by
  have hc := Cfg.primrec_components (Γ := Γ) (Q := Q)
  have hl : Primrec fun c : Cfg Γ Q => c.tape.left := fst.comp (snd.comp hc)
  have hr : Primrec fun c : Cfg Γ Q => c.tape.right := snd.comp (snd.comp (snd.comp hc))
  have hk : Primrec fun c : Cfg Γ Q => (c.state, c.tape.read) :=
    (fst.comp hc).pair (fst.comp (snd.comp (snd.comp hc)))
  let ins := fun c : Cfg Γ Q => M.table c.state c.tape.read
  have hn : Primrec fun c => (ins c).next :=
    (dom_finite (fun a : Q × Γ => (M.table a.1 a.2).next)).comp hk
  have hw : Primrec fun c => (ins c).write :=
    (dom_finite (fun a : Q × Γ => (M.table a.1 a.2).write)).comp hk
  have hd : Primrec fun c => decide ((ins c).move = Dir.left) :=
    (dom_finite (fun a : Q × Γ => decide ((M.table a.1 a.2).move = Dir.left))).comp hk
  have hd' := headD_primrec M.blank
  have hL : Primrec fun c => (ins c).next.map fun q =>
      (⟨q, c.tape.move M.blank (ins c).write .left⟩ : Cfg Γ Q) :=
    option_map hn (Cfg.primrec_mk snd ((list_tail.comp hl).comp fst) ((hd'.comp hl).comp fst)
      ((list_cons.comp hw hr).comp fst)).to₂
  have hR : Primrec fun c => (ins c).next.map fun q =>
      (⟨q, c.tape.move M.blank (ins c).write .right⟩ : Cfg Γ Q) :=
    option_map hn (Cfg.primrec_mk snd ((list_cons.comp hw hl).comp fst) ((hd'.comp hr).comp fst)
      ((list_tail.comp hr).comp fst)).to₂
  apply (Primrec.cond hd hL hR).of_eq
  intro c
  change _ = (ins c).next.map (fun q => (⟨q, c.tape.move M.blank (ins c).write (ins c).move⟩ : Cfg Γ Q))
  cases (ins c).move <;> rfl

theorem halting_re (M : Machine Γ Q) : REPred (Halts M.step) := halts_re M.step_primrec

end Machine

end UTMs

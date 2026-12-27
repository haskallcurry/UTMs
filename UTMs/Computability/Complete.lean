module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce

/-!
# Recursively enumerable completeness

We use many-one reductions and require the stronger, primitive recursive
input maps. The universal partial recursive function is evaluated on the
pair of a program index and an encoded input.
-/

@[expose] public section

namespace UTMs

/-- A recursively enumerable predicate to which every recursively enumerable
predicate reduces by a primitive recursive map. -/
structure REComplete {α : Type} [Primcodable α] (p : α → Prop) : Prop where
  re : REPred p
  reduce : ∀ {β : Type} [Primcodable β] (q : β → Prop), REPred q →
    ∃ f : β → α, Primrec f ∧ ∀ x, q x ↔ p (f x)

namespace REComplete

variable {α β : Type} [Primcodable α] [Primcodable β] {p : α → Prop} {q : β → Prop}

theorem manyOne (hp : REComplete p) (hq : REPred q) : q ≤₀ p := by
  obtain ⟨f, hf, he⟩ := hp.reduce q hq
  exact ⟨f, hf.to_comp, he⟩

theorem undecidable (hp : REComplete p) : ¬ComputablePred p := by
  intro hc
  exact ComputablePred.halting_problem 0 (ComputablePred.computable_of_manyOneReducible
    (hp.manyOne (ComputablePred.halting_problem_re 0)) hc)

theorem transfer (hp : REComplete p) (hq : REPred q) {f : α → β} (hf : Primrec f)
    (he : ∀ a, p a ↔ q (f a)) : REComplete q where
  re := hq
  reduce := by
    intro γ _ r hr
    obtain ⟨g, hg, h⟩ := hp.reduce r hr
    exact ⟨_, hf.comp hg, fun x => (h x).trans (he (g x))⟩

end REComplete

open Nat.Partrec (Code)
open Encodable Denumerable

def universalEval (n : ℕ) : Part ℕ :=
  (ofNat Code n.unpair.1).eval n.unpair.2

theorem universalEval_partrec : Partrec universalEval :=
  Code.eval_part.comp ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.unpair)).to_comp
    (Computable.snd.comp Computable.unpair)

theorem universalEval_complete : REComplete (fun n => (universalEval n).Dom) where
  re := universalEval_partrec.dom_re
  reduce := by
    intro β _ q hq
    unfold REPred Partrec at hq
    obtain ⟨c, hc⟩ := Code.exists_code.mp hq
    refine ⟨_, Primrec₂.natPair.comp (Primrec.const (encode c)) Primrec.encode, ?_⟩
    intro x
    simp [universalEval, hc, Part.assert]

end UTMs

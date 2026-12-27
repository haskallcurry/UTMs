module

public import UTMs.FourFive.Effective

/-!
# One interpreter for every partial recursive function

The input translator produces a finite word containing no blanks.
The output translator sees only a natural number measured from the
halted tape. Both translations are primitive recursive.
-/

@[expose] public section

namespace UTMs.FourFive

open List StateTransition
open Binary14.Result.Stack (of_partrec)

theorem interpreter :
    ∃ (write : ℕ → ℕ → List Sym) (decode : ℕ → ℕ),
      Primrec₂ write ∧ Primrec decode ∧ (∀ i n, Sym.blank ∉ write i n) ∧
      ∀ i n, compute decode (write i n) = (Denumerable.ofNat Nat.Partrec.Code i).eval n := by
  classical
  obtain ⟨Q,M,q,w,d,hw,hd,he⟩ := of_partrec universalEval_partrec
  refine ⟨fun i n => word M (Binary.input q (w (Nat.pair i n))), d ∘ read,
    (word_primrec M q).comp₂ (hw.comp₂ Primrec₂.natPair), hd.comp read_primrec,
    fun _ _ => clean _ _, ?_⟩
  intro i n
  have ht := he (Nat.pair i n)
  rw [universalEval, Nat.unpair_pair] at ht
  change Part.map (d ∘ fun z : Config => read (measure z.tape)) _ = _
  rw [← Part.map_map, ← compute, universal, Part.map_map, ht]

theorem functional_universality :
    ∃ (write : ℕ → ℕ → List Sym) (decode : ℕ → ℕ),
      Primrec₂ write ∧ Primrec decode ∧ (∀ i n, Sym.blank ∉ write i n) ∧
      ∀ f : ℕ →. ℕ, Partrec f ↔ ∃ i, ∀ n, compute decode (write i n) = f n := by
  obtain ⟨write, decode, hw, hr, hc, he⟩ := interpreter
  refine ⟨write, decode, hw, hr, hc, ?_⟩
  intro f
  rw [Partrec.nat_iff, Nat.Partrec.Code.exists_code]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨Encodable.encode c, fun n => by rw [he, Denumerable.ofNat_encode]⟩
  · rintro ⟨i, h⟩
    exact ⟨Denumerable.ofNat Nat.Partrec.Code i, funext (fun n => (he i n).symm.trans (h n))⟩

theorem words_re : REPred (fun w => Halts step (start w)) := by
  have h := machine.halting_re
  unfold REPred at h ⊢
  exact h.comp start_primrec.to_comp

theorem words_complete : REComplete (fun w => Halts step (start w)) := by
  classical
  obtain ⟨Q,M,q,w,hw,he⟩ := Binary.Realizable.of_partrec universalEval_partrec
  apply universalEval_complete.transfer words_re ((word_primrec M q).comp hw)
  intro n
  exact ((halts_iff M _).trans (he n)).symm

theorem halting_complete : REComplete (Halts step) :=
  words_complete.transfer machine.halting_re start_primrec (fun _ => Iff.rfl)

theorem halting_undecidable : ¬ComputablePred (Halts step) :=
  halting_complete.undecidable

end UTMs.FourFive

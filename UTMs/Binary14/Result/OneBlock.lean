module

public import UTMs.Binary14.Result.RepeatedInput

/-!
# One repetition count as input, one run length as output

Three fixed binary words and two primitive recursive maps suffice for
all partial recursive functions. The same words and maps work for each
of the three return choices of the fourteen-state machine.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open State StateTransition

theorem repeated_eval :
    ∃ (u v w : List Bool) (encode decode : ℕ → ℕ),
      u.head? = some true ∧ v ≠ [] ∧ Primrec encode ∧ Primrec decode ∧
      ∀ z, compute decode (u ++ copies (encode z) v ++ w) = universalEval z := by
  classical
  obtain ⟨Q, M, q, xs, d, hx, hd, he⟩ := Stack.of_partrec universalEval_partrec
  refine ⟨_, _, Repeat.rightWord M q, _, _, Repeat.first M q, Repeat.nonempty M q, Repeat.count_primrec.comp hx,
    hd.comp Repeat.read_primrec, ?_⟩
  intro z
  have hr := congrArg (Part.map d) (Repeat.universal M q (xs z))
  rw [Part.map_map, he] at hr
  rw [compute, Part.map_map] at hr
  exact hr

/-- Only the copy count varies, even when both program and argument vary.
The output map receives just the length of one run of ones. -/
theorem one_block_interpreter :
    ∃ (u v w : List Bool) (count : ℕ → ℕ → ℕ) (read : ℕ → ℕ),
      u.head? = some true ∧ v ≠ [] ∧ Primrec₂ count ∧ Primrec read ∧
      REComplete (fun k => Halts machine.step (Binary.input L (u ++ copies k v ++ w))) ∧
      ∀ r, r = C ∨ r = L ∨ r = M → ∀ i n,
        (eval (variant r).step (Binary.input L (u ++ copies (count i n) v ++ w))).map
          (fun c => read (gap c.tape)) = (Denumerable.ofNat Nat.Partrec.Code i).eval n := by
  obtain ⟨u, v, w, encode, read, hu, hv, he, hr, h⟩ := repeated_eval
  refine ⟨u, v, w, fun i n => encode (Nat.pair i n), read, hu, hv,
    he.comp₂ Primrec₂.natPair, hr, ?_, ?_⟩
  · have hp : Primrec fun k => u ++ copies k v ++ w :=
      Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const u) (Repetition.copies_primrec v))
        (Primrec.const w)
    have ht := input_complete.re
    unfold REPred at ht
    apply universalEval_complete.transfer (ht.comp hp.to_comp) he
    intro z
    rw [← h z]
    rfl
  · intro r hs i n
    have hu := h (Nat.pair i n)
    rw [universalEval, Nat.unpair_pair] at hu
    exact (Variant.same_result hs _ (read ∘ gap)).trans hu

end UTMs.Binary14.Result

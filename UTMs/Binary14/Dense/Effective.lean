module

public import UTMs.Binary14.Dense.Run
public import UTMs.Binary14.Solo.Effective

/-!
# Primitive recursive inputs

The table, hence also the packed layout, is fixed independently of
the source word. The numerical input and both polynomial-time inputs
are primitive recursive, including the final padding to a byte.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Primrec StateTransition

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (q : Q)

theorem solo_primrec : Primrec fun w => (solo M).file (Binary.input q w) := by
  have hh : Primrec fun w => (solo M).word (Binary.input q w) :=
    Solo.frame_primrec M q (solo M).layout
  exact (Reduce.append_padding.comp hh).of_eq fun _ => by
    rw [Decision.exported,Decision.word_length]

theorem poly_primrec : Primrec fun w => (poly M).file (Binary.input q w) := by
  have hh : Primrec fun w => (poly M).word (Binary.input q w) :=
    Reduce.Decision.frame_primrec M q (poly M).layout
  exact (Reduce.append_padding.comp hh).of_eq fun _ => by
    rw [Decision.exported,Decision.word_length]

namespace Numeric

theorem file_primrec : Primrec fun w => file M (Binary.input q w) := by
  have hh : Primrec fun w => word M (Binary.input q w) :=
    Reduce.Numeric.frame_primrec M q (layout M)
  exact (Reduce.append_padding.comp hh).of_eq fun _ => by rw [exported,word_length]

/-- Every partial recursive function, with one input convention and
one decoder for the twelve fourteen-state transition tables. -/
theorem interpreter :
    ∃ (Q : Type) (M : Binary.Machine Q) (_ : DecidableEq Q) (q : Q)
      (w : ℕ → ℕ → List Bool) (read : ℕ → ℕ),
      Primrec₂ (fun i n => file M (Binary.input q (w i n))) ∧ Primrec read ∧
      ∀ (r : Route) i n,
        (eval r.tm.step (Binary.input .L (file M (Binary.input q (w i n))))).map
          (fun z => read (Result.gap z.tape)) =
          (Denumerable.ofNat Nat.Partrec.Code i).eval n := by
  classical
  obtain ⟨Q,N,q,w,d,hw,hd,he⟩ := Result.Stack.of_partrec universalEval_partrec
  refine ⟨Q,N,inferInstance,q,fun i n => w (Nat.pair i n),d ∘ Compact.readGap,
    (file_primrec N q).comp₂ (hw.comp₂ Primrec₂.natPair),hd.comp Compact.read_primrec,?_⟩
  intro r i n
  have ht := he (Nat.pair i n)
  rw [universalEval,Nat.unpair_pair] at ht
  change Part.map (d ∘ fun z : Config => Compact.readGap (Result.gap z.tape)) _ = _
  rw [← Part.map_map,file_universal,Part.map_map,ht]

end Numeric

end UTMs.Binary14.Dense

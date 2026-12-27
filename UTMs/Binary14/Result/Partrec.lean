module

public import UTMs.Binary14.Result.Effective
public import UTMs.Binary14.Result.Numeral
public import UTMs.Binary14.Result.Variants

/-!
# A single interpreter for all partial recursive functions

Use Mathlib's universal partial recursive evaluator as one fixed source.
The two inputs of the resulting interpreter are a program index and a
natural number. The primitive recursive readout sees only the length
of a run of ones strictly to the left of the halted head.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open StateTransition

/-- A finite binary source with primitive recursive numerical interface. -/
def Realizes (f : ℕ →. ℕ) : Prop :=
  ∃ (Q : Type) (M : Binary.Machine Q) (q : Q) (w : ℕ → List Bool) (d : ℕ → ℕ),
    Primrec w ∧ Primrec d ∧
      ∀ n, (eval M.step (Binary.input q (w n))).map (d ∘ answer) = f n

namespace Stack

open Turing PartrecToTM2 BinaryWords

theorem to_binary {Λ σ : Type} [Inhabited Λ] [Inhabited σ] [Fintype σ]
    (M : Λ → TM1.Stmt Symbol Λ σ) {S : Finset Λ} (hs : TM1.Supports M S)
    {f : ℕ →. ℕ} (h : ∀ n, TM1.eval M (word n) =
      (f n).map (fun v => ListBlank.mk (word v))) : Realizes f := by
  obtain ⟨k, enc, dec, h₀, hinv⟩ := TM1to1.exists_enc_dec (Γ := Symbol)
  have hi : Function.Injective enc := Function.LeftInverse.injective hinv
  let B := TM1to1.tr enc dec M
  have hb := TM1to0.tr_supports B (TM1to1.tr_supports enc dec M hs)
  have hp : Primrec fun n => pack enc (word n) := Primrec.list_flatMap word_primrec
    ((Primrec.dom_finite (fun x => (enc x).toList)).comp Primrec.snd).to₂
  refine ⟨_, Binary.Post.machine hb, Binary.Post.entry hb, _, _, hp, numeral_primrec enc, ?_⟩
  intro n
  rw [← Part.map_map, post_output hb, TM1to0.tr_eval]
  by_cases hn : (f n).Dom
  · obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hn
    have hu : ListBlank.mk (word v) ∈ TM1.eval M (word n) := by
      rw [h]; exact (Part.mem_map_iff _).mpr ⟨_, hv, rfl⟩
    have ht := BinaryWords.output enc dec M h₀ hinv hu
    change ListBlank.mk _ ∈ TM1.eval B _ at ht
    rw [Part.eq_some_iff.mpr ht, Part.eq_some_iff.mpr hv]
    exact congrArg Part.some (numeral_correct enc hi h₀ v)
  · have hn' : ¬(TM1.eval B (pack enc (word n))).Dom := by
      intro he
      have hh := (BinaryWords.dom enc dec M h₀ hinv _).mp he
      rw [h] at hh
      exact hn hh
    exact Part.ext (fun v => iff_of_false (fun hv => hn' hv.choose) (fun hv => hn hv.choose))

theorem of_partrec {f : ℕ →. ℕ} (hf : Partrec f) : Realizes f := by
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  let _ := entryState c
  apply to_binary (TM2to1.tr tr) (TM2to1.tr_supports tr (tr_supports c .halt))
  exact eval_code c (fun n => hc ⟨[n], rfl⟩)

end Stack

open State

/-- Evaluate on a word extending right from the head, initially in L. -/
def compute (read : ℕ → ℕ) (w : List Bool) : Part ℕ :=
  (eval machine.step (Binary.input L w)).map (fun c => read (gap c.tape))

theorem realize {f : ℕ →. ℕ} (hf : Partrec f) :
    ∃ (write : ℕ → List Bool) (read : ℕ → ℕ),
      Primrec write ∧ Primrec read ∧ (∀ n, (write n).head? = some true) ∧
      ∀ n, compute read (write n) = f n := by
  classical
  obtain ⟨Q, M, q, w, d, hw, hd, he⟩ := Stack.of_partrec hf
  refine ⟨_, _, (inputWord_primrec M q).comp hw, hd.comp readGap_primrec, ?_, ?_⟩
  · exact fun _ => first_bit _ _
  · intro n
    change (eval _ (Binary.input _ (inputWord M (Binary.input q (w n))))).map
      (d ∘ fun t : Config => decode t.tape) = f n
    rw [← Part.map_map, universal, Part.map_map, he]

/-- One pair of primitive recursive maps works for all program indices
and data. A divergent evaluation is represented by divergence of the
fixed fourteen-state machine. -/
theorem interpreter :
    ∃ (write : ℕ → ℕ → List Bool) (read : ℕ → ℕ),
      Primrec₂ write ∧ Primrec read ∧ (∀ i n, (write i n).head? = some true) ∧
      ∀ i n, compute read (write i n) = (Denumerable.ofNat Nat.Partrec.Code i).eval n := by
  obtain ⟨write, read, hw, hr, h₁, he⟩ := realize universalEval_partrec
  refine ⟨fun i n => write (Nat.pair i n), read, hw.comp₂ Primrec₂.natPair, hr,
    fun _ _ => h₁ _, ?_⟩
  intro i n
  rw [he, universalEval, Nat.unpair_pair]

/-- Exactly the partial recursive functions occur, with a fixed input
format and fixed output convention. Only the index i changes. -/
theorem functional_universality :
    ∃ (write : ℕ → ℕ → List Bool) (read : ℕ → ℕ),
      Primrec₂ write ∧ Primrec read ∧ (∀ i n, (write i n).head? = some true) ∧
      ∀ f : ℕ →. ℕ, Partrec f ↔ ∃ i, ∀ n, compute read (write i n) = f n := by
  obtain ⟨write, read, hw, hr, h₁, he⟩ := interpreter
  refine ⟨write, read, hw, hr, h₁, ?_⟩
  intro f
  rw [Partrec.nat_iff, Nat.Partrec.Code.exists_code]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨Encodable.encode c, fun n => by rw [he, Denumerable.ofNat_encode]⟩
  · rintro ⟨i, h⟩
    exact ⟨Denumerable.ofNat Nat.Partrec.Code i, funext (fun n => (he i n).symm.trans (h n))⟩

/-- All three machines interpret the same programs using the very same
input words and the same function of a single run length. -/
theorem shared_interpreter :
    ∃ (write : ℕ → ℕ → List Bool) (read : ℕ → ℕ),
      Primrec₂ write ∧ Primrec read ∧ (∀ i n, (write i n).head? = some true) ∧
      ∀ r, r = C ∨ r = L ∨ r = M → ∀ i n,
        (eval (variant r).step (Binary.input L (write i n))).map (fun c => read (gap c.tape)) =
          (Denumerable.ofNat Nat.Partrec.Code i).eval n := by
  obtain ⟨write, read, hw, hr, h₁, he⟩ := interpreter
  refine ⟨write, read, hw, hr, h₁, ?_⟩
  intro r h i n
  exact (Variant.same_result h _ (read ∘ gap)).trans (he i n)

end UTMs.Binary14.Result

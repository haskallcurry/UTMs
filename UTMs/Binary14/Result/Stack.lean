module

public import UTMs.Binary14.Result.Post

/-!
# Mathlib's stack program returns a numeral on its main stack

The other three stacks are empty at halt. Projecting each track of
the TM1 tape therefore identifies the whole output with the translated
input format for that numeral.
-/

@[expose] public section

namespace UTMs.Binary14.Result.Stack

open Turing StateTransition PartrecToTM2

theorem tracks {K Λ σ : Type} {Γ : K → Type} {a b : TM2.Cfg Γ Λ σ}
    {x y : TM1.Cfg (TM2to1.Γ' K Γ) (TM2to1.Λ' K Γ Λ σ) σ}
    (hx : TM2to1.TrCfg a x) (hy : TM2to1.TrCfg b y) (hs : a.stk = b.stk) :
    x.Tape = y.Tape := by
  cases hx with
  | mk l hl =>
    cases hy with
    | mk r hr =>
      have he : l = r := by
        apply ListBlank.ext
        intro n
        funext k
        rw [← proj_map_nth, ← proj_map_nth k r, hl, hr]
        dsimp only at hs
        rw [hs]
      rw [he]

abbrev Symbol := TM2to1.Γ' K' (fun _ => Γ')

def word (n : ℕ) : List Symbol := TM2to1.trInit K'.main (trList [n])

def cell (a : Γ') : Symbol :=
  (false, Function.update (fun _ => none) K'.main (some a))

def bottom : Symbol :=
  (true, Function.update (fun _ => none) K'.main (some Γ'.cons))

theorem word_eq (n : ℕ) : word n = bottom :: (trNat n).reverse.map cell := by
  simp only [word, TM2to1.trInit, trList, List.reverse_append, List.reverse_singleton,
    List.singleton_append]
  rfl

scoped instance : Fintype K' :=
  ⟨{.main, .rev, .aux, .stack}, by intro k; cases k <;> simp⟩

noncomputable scoped instance : Primcodable Symbol := Primcodable.ofEquiv _ (Fintype.equivFin Symbol)

theorem word_primrec : Primrec word := by
  let _ : Primcodable Γ' := Primcodable.ofEquiv _ (Fintype.equivFin Γ')
  have hp : Primrec trNat := Binary.Realizable.trNat_primrec
  have hh : Primrec fun n => bottom :: (trNat n).reverse.map cell :=
    Primrec.list_cons.comp (Primrec.const bottom)
      (Primrec.list_map (Primrec.list_reverse.comp hp)
        ((Primrec.dom_finite cell).comp Primrec.snd).to₂)
  exact hh.of_eq fun n => (word_eq n).symm

@[instance_reducible] def entryState (c : ToPartrec.Code) : Inhabited Λ' := ⟨trNormal c .halt⟩

theorem init_stacks (c : ToPartrec.Code) (n : ℕ) :
    letI := entryState c
    (TM2.init K'.main (trList [n]) : Cfg').stk = (halt [n]).stk := by
  let _ := entryState c
  funext k
  cases k <;> rfl

theorem eval_code {f : ℕ →. ℕ} (c : ToPartrec.Code)
    (hc : ∀ n : ℕ, c.eval [n] = pure <$> f n) (n : ℕ) :
    letI := entryState c
    TM1.eval (TM2to1.tr tr) (word n) =
      (f n).map (fun v => ListBlank.mk (word v)) := by
  let _ := entryState c
  have he : (TM2.init K'.main (trList [n]) : Cfg') = init c [n] := by
    unfold TM2.init init
    congr 1
    funext k
    cases k <;> rfl
  have h₂ : eval (TM2.step tr) (TM2.init K'.main (trList [n])) =
      (f n).map (fun v => halt [v]) := by
    rw [he, PartrecToTM2.tr_eval, hc]
    rfl
  by_cases hn : (f n).Dom
  · obtain ⟨v, hv⟩ := Part.dom_iff_mem.mp hn
    have hu : halt [v] ∈ eval (TM2.step tr) (TM2.init K'.main (trList [n])) := by
      rw [h₂]
      exact (Part.mem_map_iff _).mpr ⟨_, hv, rfl⟩
    obtain ⟨d, hd, ht⟩ := StateTransition.tr_eval (TM2to1.tr_respects tr)
      (TM2to1.trCfg_init _ _) hu
    have hs := tracks hd (TM2to1.trCfg_init K'.main (trList [v])) (init_stacks c v).symm
    rw [Part.eq_some_iff.mpr hv]
    change TM1.eval _ _ = Part.some (ListBlank.mk (word v))
    apply Part.eq_some_iff.mpr
    apply (Part.mem_map_iff _).mpr
    refine ⟨d, ht, ?_⟩
    rw [hs, TM1.init, Turing.Tape.mk₁, Turing.Tape.mk₂, Turing.Tape.mk'_right₀]
    rfl
  · have hn' : ¬(TM1.eval (TM2to1.tr tr) (word n)).Dom := by
      intro h
      have hh := (TM2to1.tr_eval_dom tr K'.main (trList [n])).mp h
      change (eval (TM2.step tr) (TM2.init K'.main (trList [n]))).Dom at hh
      rw [h₂] at hh
      exact hn hh
    exact Part.ext (fun v => iff_of_false (fun h => hn' h.choose) (fun h => hn h.choose))

end UTMs.Binary14.Result.Stack

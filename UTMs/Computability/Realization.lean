module

public import UTMs.Computability.Post
public import Mathlib.Computability.TuringMachine.StackTuringMachine
public import Mathlib.Computability.Primrec.List

/-!
# From Mathlib's higher-level machines to binary machines

We track primitive recursiveness of the *input* translation at every
stage. Each source program yields one fixed finite binary machine.
-/

@[expose] public section

namespace UTMs.Binary

open Turing StateTransition

def Realizable (p : ℕ → Prop) : Prop :=
  ∃ (Q : Type) (M : Machine Q) (q : Q) (inputWord : ℕ → List Bool),
    Primrec inputWord ∧ ∀ n, Halts M.step (input q (inputWord n)) ↔ p n

namespace Realizable

variable {p : ℕ → Prop}

theorem of_TM0 {Λ : Type} [Inhabited Λ] (P : TM0.Machine Bool Λ) {S : Finset Λ}
    (hs : TM0.Supports P ↑S) {w : ℕ → List Bool} (hw : Primrec w)
    (h : ∀ n, (TM0.eval P (w n)).Dom ↔ p n) : Realizable p :=
  ⟨_, Post.machine hs, Post.entry hs, w, hw, fun n => (Post.correct hs _).trans (h n)⟩

theorem of_TM1 {Γ Λ σ : Type} [Inhabited Γ] [Fintype Γ] [Primcodable Γ]
    [Inhabited Λ] [Inhabited σ] [Fintype σ] (M : Λ → TM1.Stmt Γ Λ σ) {S : Finset Λ}
    (hs : TM1.Supports M S) {w : ℕ → List Γ} (hw : Primrec w)
    (h : ∀ n, (TM1.eval M (w n)).Dom ↔ p n) : Realizable p := by
  obtain ⟨k, enc, dec, h₀, hinv⟩ := TM1to1.exists_enc_dec (Γ := Γ)
  let block (a : Γ) := (enc a).toList
  have hp : Primrec fun n => (w n).flatMap block :=
    Primrec.list_flatMap hw ((Primrec.dom_finite block).comp Primrec.snd).to₂
  let B := TM1to1.tr enc dec M
  have hB := TM1to1.tr_supports enc dec M hs
  apply of_TM0 (TM1to0.tr B) (TM1to0.tr_supports B hB) hp
  intro n
  rw [TM1to0.tr_eval]
  refine Iff.trans ?_ (h n)
  have he : TM1to1.trCfg enc h₀ (TM1.init (w n) : TM1.Cfg Γ Λ σ) =
      TM1.init ((w n).flatMap block) := by
    simp only [TM1to1.trCfg, TM1.init, Turing.Tape.mk₁, Turing.Tape.mk₂, TM1to1.trTape_mk',
      TM1to1.trTape', ListBlank.flatMap_mk, List.flatMap_nil]
    rfl
  exact tr_eval_dom (TM1to1.tr_respects dec M (enc0 := h₀) hinv) he

theorem of_TM2 {K Λ σ : Type} {Γ : K → Type} [DecidableEq K] [Fintype K]
    [∀ k, Fintype (Γ k)] [Inhabited Λ] [Inhabited σ] [Fintype σ]
    (M : Λ → TM2.Stmt Γ Λ σ) {S : Finset Λ} (hs : TM2.Supports M S)
    (k : K) [Primcodable (Γ k)] {w : ℕ → List (Γ k)} (hw : Primrec w)
    (h : ∀ n, (TM2.eval M k (w n)).Dom ↔ p n) : Realizable p := by
  let A := TM2to1.Γ' K Γ
  let _ : Primcodable (TM2to1.Γ' K Γ) := Primcodable.ofEquiv _ (Fintype.equivFin A)
  let cell : Γ k → A := fun a => (false, Function.update (fun _ => none) k (some a))
  let mark : A → A := fun a => (true, a.2)
  have hcells : Primrec fun n => (w n).reverse.map cell :=
    Primrec.list_map (Primrec.list_reverse.comp hw)
      ((Primrec.dom_finite cell).comp Primrec.snd).to₂
  have hp : Primrec fun n => TM2to1.trInit k (w n) :=
    Primrec.list_cons.comp ((Primrec.dom_finite mark).comp (Primrec.list_headI.comp hcells))
      (Primrec.list_tail.comp hcells)
  exact of_TM1 (TM2to1.tr M) (TM2to1.tr_supports M hs) hp
    fun n => (TM2to1.tr_eval_dom M k (w n)).trans (h n)

end Realizable

end UTMs.Binary

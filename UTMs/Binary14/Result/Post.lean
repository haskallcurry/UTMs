module

public import UTMs.Binary14.Result.Universal

/-!
# Outputs across Mathlib's single-tape translations

Mathlib represents a half tape by a list modulo trailing blanks. The
little-endian numerical value is invariant under that identification.
Converting a larger alphabet to binary replaces each output symbol by
the same fixed-length code used for input.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open Turing StateTransition Binary Binary.Post List

theorem number_zeros (n : ℕ) : number (replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [replicate_succ, number, ih]; rfl

theorem number_append (u v : List Bool) :
    number (u ++ v) = number u + 2^u.length * number v := by
  induction u with
  | nil => simp [number]
  | cons b u ih =>
    rw [cons_append, number, ih, number, length_cons, Nat.pow_succ, Nat.mul_comm _ 2,
      Nat.mul_assoc 2]
    omega

def halfValue (l : ListBlank Bool) : ℕ :=
  l.liftOn number (by
    rintro u _ ⟨i, rfl⟩
    rw [number_append, Bool.default_bool, number_zeros, Nat.mul_zero, Nat.add_zero])

variable {Λ : Type} [Inhabited Λ] {S : Finset Λ} {P : TM0.Machine Bool Λ}
    (hs : TM0.Supports P ↑S)

theorem post_respects : Respects (TM0.step P) (Post.machine hs).step (Post.Represents S) := by
  intro c d h
  cases ht : TM0.step P c with
  | some e => exact (Post.simulates hs).step h ht
  | none =>
    cases h with
    | normal q t =>
      change (Post.machine hs).step _ = none
      simp only [Binary.Machine.step, Binary.Machine.fetch, Post.machine, Post.table,
        Option.map_eq_none_iff, Option.pmap_eq_none_iff]
      exact Option.map_eq_none_iff.mp ht

theorem post_output (w : List Bool) :
    (eval (Post.machine hs).step (input (Post.entry hs) w)).map answer =
      (TM0.eval P w).map halfValue := by
  have he : Turing.Tape.mk₁ w = view (UTMs.Tape.atRight false [] w) := by cases w <;> rfl
  have hi : Post.Represents S (TM0.init w) (input (Post.entry hs) w) := by
    rw [TM0.init, he]
    exact .normal ⟨default, hs.1⟩ _
  rw [TM0.eval, Part.map_map]
  apply Part.ext
  intro n
  rw [Part.mem_map_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨d, h, hd⟩ := tr_eval_rev (post_respects hs) hi hc
    exact ⟨_, hd, by cases h; rfl⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨d, h, hd⟩ := StateTransition.tr_eval (post_respects hs) hi hc
    exact ⟨_, hd, by cases h; rfl⟩

namespace BinaryWords

variable {Γ σ : Type} [Inhabited Γ] [Inhabited σ] {k : ℕ}
    (enc : Γ → List.Vector Bool k) (dec : List.Vector Bool k → Γ) (M : Λ → TM1.Stmt Γ Λ σ)
    (h₀ : enc default = List.Vector.replicate k false) (hinv : ∀ a, dec (enc a) = a)

def pack (w : List Γ) := w.flatMap fun x => (enc x).toList

include h₀ in
theorem init (w : List Γ) :
    TM1to1.trCfg enc h₀ (TM1.init w : TM1.Cfg Γ Λ σ) = TM1.init (pack enc w) := by
  simp only [TM1to1.trCfg, TM1.init, Turing.Tape.mk₁, Turing.Tape.mk₂, TM1to1.trTape_mk',
    TM1to1.trTape', ListBlank.flatMap_mk, flatMap_nil]
  rfl

include h₀ hinv in
theorem dom (w : List Γ) :
    (TM1.eval (TM1to1.tr enc dec M) (pack enc w)).Dom ↔ (TM1.eval M w).Dom :=
  tr_eval_dom (TM1to1.tr_respects dec M (enc0 := h₀) hinv) (init enc h₀ w)

include h₀ hinv in
theorem output {w v : List Γ} (h : ListBlank.mk v ∈ TM1.eval M w) :
    ListBlank.mk (pack enc v) ∈ TM1.eval (TM1to1.tr enc dec M) (pack enc w) := by
  obtain ⟨c, hc, he⟩ := (Part.mem_map_iff _).mp h
  obtain ⟨d, rfl, hd⟩ := StateTransition.tr_eval
    (TM1to1.tr_respects dec M (enc0 := h₀) hinv) (init enc h₀ w) hc
  apply (Part.mem_map_iff _).mpr
  refine ⟨_, hd, ?_⟩
  change c.Tape.right₀ = ListBlank.mk v at he
  simp only [TM1to1.trCfg, TM1to1.trTape, TM1to1.trTape', Turing.Tape.mk'_right₀, he,
    ListBlank.flatMap_mk]
  rfl

end BinaryWords

end UTMs.Binary14.Result

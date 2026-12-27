module

public import UTMs.Computability.Realization
public import Mathlib.Computability.TuringMachine.ToPartrec

/-!
# Realizing partial recursive domains

Mathlib compiles partial recursive programs to a four-stack machine.
We prove that its binary numeral input convention is primitive recursive,
then use the finite supports in Mathlib's simulation theorems.
-/

@[expose] public section

namespace UTMs.Binary.Realizable

open Turing PartrecToTM2 Primrec

private theorem trNat_pos (n : ℕ) (hn : n ≠ 0) :
    trNat n = (if n % 2 = 0 then Γ'.bit0 else Γ'.bit1) :: trNat (n/2) := by
  obtain ⟨x, rfl⟩ : ∃ x : PosNum, n = (x : ℕ) := by
    have h := (Num.to_of_nat n).symm
    generalize (n : Num) = k at h
    cases k with
    | zero => exact (hn h).elim
    | pos x => exact ⟨x, h⟩
  cases x with
  | one => rfl
  | bit0 m =>
    rw [trNat, PosNum.of_to_nat, PosNum.cast_bit0, ite_eq_left (by omega),
      show ((m : ℕ)+m)/2 = (m : ℕ) by omega, trNat, PosNum.of_to_nat]
    rfl
  | bit1 m =>
    rw [trNat, PosNum.of_to_nat, PosNum.cast_bit1, ite_eq_right (by omega),
      show ((m : ℕ)+m+1)/2 = (m : ℕ) by omega, trNat, PosNum.of_to_nat]
    rfl

noncomputable local instance : Primcodable Γ' := Primcodable.ofEquiv _ (Fintype.equivFin Γ')

private theorem trNat_primrec : Primrec trNat := by
  let recArg (n : ℕ) := if n = 0 then [] else [n/2]
  let build (n : ℕ) (prev : List (List Γ')) :=
    some (if n = 0 then [] else
      (if n % 2 = 0 then Γ'.bit0 else Γ'.bit1) :: prev.headI)
  have ha : Primrec recArg :=
    Primrec.ite (Primrec.eq.comp .id (const 0)) (const [])
      (list_cons.comp (nat_div.comp .id (const 2)) (const []))
  have hb : Primrec₂ build :=
    (option_some.comp (Primrec.ite (Primrec.eq.comp fst (const 0)) (const [])
      (list_cons.comp (Primrec.ite (Primrec.eq.comp (nat_mod.comp fst (const 2)) (const 0))
        (const Γ'.bit0) (const Γ'.bit1)) (list_headI.comp snd)))).to₂
  apply nat_omega_rec' trNat Primrec.id ha hb
  · intro n m hm
    by_cases h : n = 0
    · simp [recArg, h] at hm
    · simp [recArg, h] at hm
      change m < n
      omega
  · intro n
    by_cases h : n = 0
    · simp [recArg, build, h]
    · simp only [build, recArg, ite_eq_right h, List.map_cons, List.map_nil]
      exact congrArg some (trNat_pos n h).symm

local instance : Fintype K' :=
  ⟨{.main, .rev, .aux, .stack}, by intro k; cases k <;> simp⟩

/-- For every unary partial recursive function, there is a *fixed* finite
binary machine recognizing its domain with a primitive recursive input map. -/
theorem of_partrec {f : ℕ →. ℕ} (hf : Partrec f) : Realizable fun n => (f n).Dom := by
  obtain ⟨c, hc⟩ := ToPartrec.Code.exists_code (Nat.Partrec'.part_iff₁.mpr hf)
  let _ : Inhabited Λ' := ⟨trNormal c .halt⟩
  have hp : Primrec fun n => trList [n] := list_append.comp trNat_primrec (const [Γ'.cons])
  apply of_TM2 (Γ := fun _ : K' => Γ') (σ := Option Γ') (Λ := Λ')
    tr (tr_supports c .halt) K'.main hp
  intro n
  have he : (TM2.init K'.main (trList [n]) :
      TM2.Cfg (fun _ : K' => Γ') Λ' (Option Γ')) = init c [n] := by
    unfold TM2.init init
    congr 1
    funext k
    cases k <;> rfl
  have hcode : c.eval [n] = pure <$> f n := hc ⟨[n], rfl⟩
  unfold TM2.eval
  rw [he, tr_eval, hcode]
  rfl

end UTMs.Binary.Realizable

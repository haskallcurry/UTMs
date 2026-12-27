module

public import UTMs.Binary14.Result.Readout

/-!
# Primitive recursive readout

All arithmetic used by the output decoder, including removal of factors
of two, is primitive recursive. Only the cells strictly left of the
halted head are examined.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open Primrec

theorem pow_two : Primrec (fun n : ℕ => 2^n) := by
  have hp := nat_rec₁ 1 (f := fun _ n => 2*n) (nat_double.comp snd).to₂
  apply hp.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_comm, ← ih]

theorem log_two : Primrec Nat.log2 := by
  have h : Primrec fun n => Nat.findGreatest (fun k => 2^k ≤ n) n :=
    nat_findGreatest .id (nat_le.comp (pow_two.comp snd) fst)
  apply h.of_eq
  intro n
  by_cases hn : n = 0
  · subst n; rfl
  exact Nat.findGreatest_eq_iff.mpr ⟨Nat.log2_le_self _, fun _ => Nat.log2_self_le hn,
    fun _ hi _ => Nat.not_le.mpr ((Nat.log2_lt hn).mp hi)⟩

theorem ceiling_log_two : Primrec (Nat.clog 2) := by
  have h : Primrec fun n : ℕ => if 1 < n then (n-1).log2 + 1 else 0 :=
    Primrec.ite (nat_lt.comp (const 1) .id)
      (nat_add.comp (log_two.comp (nat_sub.comp .id (const 1))) (const 1)) (const 0)
  apply h.of_eq
  intro n
  split
  · rename_i hn
    have hz : n-1 ≠ 0 := by omega
    apply Nat.le_antisymm
    · apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      have := Nat.log2_self_le hz
      omega
    · apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      have := (Nat.log2_lt hz).mp (Nat.lt_succ_self _)
      omega
  · have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> simp

theorem oddPart_primrec : Primrec oddPart := by
  let even := fun n : ℕ => 0 < n ∧ n % 2 = 0
  let _ : DecidablePred even := fun n => inferInstanceAs (Decidable (0 < n ∧ n % 2 = 0))
  let args := fun n => if even n then [n/2] else []
  let step := fun (n : ℕ) (xs : List ℕ) => some (if even n then xs.headI else n)
  have he : PrimrecPred even :=
    (nat_lt.comp (const 0) .id).and (Primrec.eq.comp (nat_mod.comp .id (const 2)) (const 0))
  have ha : Primrec args :=
    Primrec.ite he (list_cons.comp (nat_div.comp .id (const 2)) (const [])) (const [])
  have hs : Primrec₂ step :=
    (option_some.comp (Primrec.ite (he.comp fst) (list_headI.comp snd) fst)).to₂
  apply nat_omega_rec' oddPart Primrec.id ha hs
  · intro n m hm
    by_cases h : even n
    · simp [args, h] at hm
      subst m; exact Nat.div_lt_self h.1 (by decide)
    · simp [args, h] at hm
  · intro n
    by_cases h : even n
    · suffices some (oddPart (n/2)) = some (oddPart n) by
        simpa [args, step, h] using this
      conv_rhs => rw [oddPart, dite_eq_left h]
    · suffices some n = some (oddPart n) by simpa [args, step, h] using this
      rw [oddPart, dite_eq_right h]

/-- The decoder needs only the length of one run of ones. -/
def readGap (g : ℕ) :=
  let n := oddPart (g - 3) / 18
  n % 2^(n.log2 - 9)

theorem readGap_eq (t : Tape Bool) : readGap (gap t) = decode t := rfl

theorem readGap_primrec : Primrec readGap := by
  have hc : Primrec fun g => oddPart (g - 3) / 18 :=
    nat_div.comp (oddPart_primrec.comp (nat_sub.comp .id (const 3))) (const 18)
  exact nat_mod.comp hc (pow_two.comp (nat_sub.comp (log_two.comp hc) (const 9)))

theorem gap_primrec : Primrec fun l : List Bool => (l.tail.takeWhile id).length :=
  list_length.comp ((list_takeWhile Primrec.id).comp list_tail)

/-- From the left tape alone, in order of increasing distance from the head. -/
def readLeft (l : List Bool) := decode ⟨l, false, []⟩

theorem readLeft_primrec : Primrec readLeft := readGap_primrec.comp gap_primrec

theorem decode_primrec : Primrec fun c : Config => decode c.tape :=
  readLeft_primrec.comp (fst.comp (snd.comp Cfg.primrec_components))

end UTMs.Binary14.Result

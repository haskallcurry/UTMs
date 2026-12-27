module

public import UTMs.Binary14.Boundary.Files
public import UTMs.Binary14.Boundary.Finish

/-!
# Polynomial time on all twenty-four tables

The common time bound already reserves a factor of two for variation
in the physical table. The new turns fit that same factor.
-/

@[expose] public section

namespace UTMs.Binary14.Boundary

open Dense

variable (p : Choice) {Q α : Type} {M : Binary.Machine Q} {c d : Binary.Config Q} {t : ℕ}

theorem file_time (D : Decision M α) (hr : runFor M.step t c = some d) (hd : M.step d = none) :
    ∃ n, n ≤ 150*(D.work (Poly.size c) t*D.period)^2 ∧ Finishes (select p) (D.file c) n := by
  obtain ⟨k,hk,_,hu⟩ := D.complete hr hd
  have he := D.certified.end_run (D.active c) hu
  obtain ⟨n,hs,hn⟩ := Motion.Timing.steps_bound D.layout (c := D.start c) (D.zero c) he
  have hw := (framed D.layout 0 _).pad (D.padding c)
  obtain ⟨m,_,hm,hf⟩ := bound p hw (Finishes.pad hs (D.padding c))
  rw [Decision.start, Reduce.Plan.convert, List.length_map] at hn
  have hp := Nat.pow_le_pow_left (Nat.mul_le_mul_right D.period hk) 2
  rw [Decision.period] at hp ⊢
  exact ⟨m,by omega,hf⟩

variable [DecidableEq Q]

theorem solo_polynomial (ht : runFor M.step t c = some d) (hs : M.step d = none) :
    let m := Poly.size c
    ∃ n, n ≤ 150*((t+1)*((15*(m+t)+21)*(m+t+6))*(solo M).period)^2 ∧
      Finishes (select p) ((solo M).file c) n := by
  obtain ⟨n,hn,hr⟩ := file_time p (solo M) ht hs
  exact ⟨n,hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    (Solo.work_le _ _)) _)),hr⟩

theorem poly_polynomial (ht : runFor M.step t c = some d) (hs : M.step d = none) :
    let m := Poly.size c
    ∃ n, n ≤ 150*((336*((t+1)*(m+t+1)^2))*(poly M).period)^2 ∧
      Finishes (select p) ((poly M).file c) n := by
  obtain ⟨n,hn,hr⟩ := file_time p (poly M) ht hs
  exact ⟨n,hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_left _ (Poly.work_le _ _))) _)),hr⟩

end UTMs.Binary14.Boundary

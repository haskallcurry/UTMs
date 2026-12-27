module

public import UTMs.Binary14.Reduce.Packets

/-!
# Executing either reduced compiler at packet resolution

The numerical input can be exponentially long in the source stacks.
If the budget does not even cover the initial queue, the runner can
return early without expanding those stacks.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce

open List StateTransition

theorem pending {α : Type} (T : Compact.Rules α) (c : Counter.Cfg α) {k : ℕ}
    (h : k ≤ c.data.length) : ∃ d, runFor T.tick k c = some d := by
  induction k generalizing c with
  | zero => exact ⟨c,rfl⟩
  | succ k ih =>
    rcases c with ⟨q,_|⟨x,xs⟩⟩
    · exact False.elim (Nat.not_succ_le_zero _ h)
    · let u : Counter.Cfg α := ⟨Compact.advance q (T.move x),xs ++ T.out x q⟩
      have hh : k ≤ xs.length := Nat.le_of_succ_le_succ h
      have hu : k ≤ u.data.length := by simpa [u] using hh.trans (Nat.le_add_right _ (T.out x q).length)
      exact ih u hu

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

namespace Numeric

theorem ends : Plan.Ends (Compact.target M) (start c) := by
  intro k q h
  have he : (⟨q,[]⟩ : Counter.Cfg _) ∈ eval (Compact.target M).tick (start c) :=
    mem_eval.mpr ⟨reaches_of_runFor h,rfl⟩
  have hh : Halts M.step c :=
    ((Compact.packet_simulation M).halts_iff (b := start c) ⟨_,Result.initial_ready c,rfl⟩).mp
      he.choose
  obtain ⟨d,hd,hs⟩ := UTMs.halts_iff.mp hh
  obtain ⟨t,ht⟩ := runFor_of_reaches hd
  obtain ⟨_,hk,_⟩ := Compact.packet_count (Result.initial_ready c) ht hs
  have he' : (⟨3,[]⟩ : Counter.Cfg _) ∈ eval (Compact.target M).tick (start c) :=
    mem_eval.mpr ⟨reaches_of_runFor hk,rfl⟩
  exact congrArg Counter.Cfg.pos (Part.mem_unique he he')

def packets (fuel : ℕ) (timed : Bool) :=
  if fuel < 4*Compact.letters c then none
  else (plan M).packets (Compact.target M) (start c) (offset M c) Compact.readGap fuel timed

theorem packets_correct (fuel : ℕ) (timed : Bool) :
    Plan.Accurate (Compact.target M) (start c) Compact.readGap (fileWord M c) fuel timed
      (packets M c fuel timed) := by
  rw [packets]
  split
  · rename_i h
    apply pending
    have he : (start c).data.length = 4*(Result.initial c).length :=
      Compact.short_length (Compact.initial_short c)
    rw [he,← Compact.letters_ok]
    exact h
  · exact (certified M).packets_correct _ _ (active M c) (padding M c) (ends M c) _ _

theorem output {fuel : ℕ} {timed : Bool} {a : Report} (h : packets M c fuel timed = some a) :
    (eval M.step c).map Result.answer = Part.some a.output := by
  have hs := packets_correct M c fuel timed
  rw [h,Plan.Accurate] at hs
  obtain ⟨_,_,hm,he,_⟩ := hs
  have hu := congrArg (Part.map Compact.readGap) (hm Route.base).1
  rw [Part.map_map,Part.map_some,he] at hu
  exact (file_universal M c Route.base).symm.trans hu

end Numeric

namespace Decision

def packets (fuel : ℕ) (timed : Bool) :=
  (plan M).packets (table M) (Poly.initial M c) 0 decode fuel timed

theorem packets_correct (fuel : ℕ) (timed : Bool) :
    Plan.Accurate (table M) (Poly.initial M c) decode (fileWord M c) fuel timed
      (packets M c fuel timed) :=
  (certified M).packets_correct 0 decode (active M c) (padding M c)
    (fun h => Poly.final_pos M c h) fuel timed

theorem output {fuel : ℕ} {timed : Bool} {a : Report} (h : packets M c fuel timed = some a) :
    (eval M.step c).map bit = Part.some a.output := by
  have hs := packets_correct M c fuel timed
  rw [h,Plan.Accurate] at hs
  obtain ⟨_,_,hm,he,_⟩ := hs
  have hu := congrArg (Part.map Poly.read) (hm Route.base).1
  rw [Part.map_map,Part.map_some] at hu
  have hh := congrArg (Part.map Bool.toNat) ((file_universal M c Route.base).1.symm.trans hu)
  rw [Part.map_map,Part.map_some] at hh
  rw [← he]
  exact hh

end Decision

end UTMs.Binary14.Reduce

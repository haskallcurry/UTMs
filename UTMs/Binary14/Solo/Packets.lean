module

public import UTMs.Binary14.Solo.Predict
public import UTMs.Binary14.Reduce.Packets

/-!
# Measured execution of the single-record queue

Execute the reduced packet operations without consulting the source
runner. The optional time is the exact number of head moves on the
reference table, including the final cleanup and byte alignment.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List StateTransition
open Reduce (Plan Report)
open Reduce.Decision (bit decode)

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

theorem ends : Plan.Ends (table M) (initial M c) := by
  intro k q h
  have he : (⟨q,[]⟩ : Counter.Cfg _) ∈ eval (table M).tick (initial M c) :=
    mem_eval.mpr ⟨reaches_of_runFor h,rfl⟩
  have hh : Halts M.step c :=
    ((packet_simulation M).halts_iff (b := initial M c) ⟨_,load_stores c,rfl⟩).mp he.choose
  obtain ⟨d,hd,hs⟩ := UTMs.halts_iff.mp hh
  obtain ⟨t,ht⟩ := runFor_of_reaches hd
  obtain ⟨_,_,_,hk⟩ := complete M ht hs
  have he' : (⟨3,[]⟩ : Counter.Cfg _) ∈ eval (table M).tick (initial M c) :=
    mem_eval.mpr ⟨reaches_of_runFor hk,rfl⟩
  exact congrArg Counter.Cfg.pos (Part.mem_unique he he')

def packets (fuel : ℕ) (timed : Bool) :=
  (plan M).packets (table M) (initial M c) 0 decode fuel timed

theorem packets_correct (fuel : ℕ) (timed : Bool) :
    Plan.Accurate (table M) (initial M c) decode (fileWord M c) fuel timed
      (packets M c fuel timed) :=
  (certified M).packets_correct 0 decode (active M c) (padding M c) (ends M c) fuel timed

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

end UTMs.Binary14.Solo

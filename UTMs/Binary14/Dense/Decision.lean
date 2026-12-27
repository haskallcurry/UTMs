module

public import UTMs.Binary14.Dense.Packets
public import UTMs.Binary14.Solo.Packets
public import UTMs.Binary14.Solo.Bound

/-!
# Compiling both polynomial-time simulations

A decision program has a zero initial counter. On halting the parity
of the number of packet operations determines the scanned bit. The
number of input and executed packets controls the physical time.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List StateTransition Watch
open Compact (Rules Bits)
open Reduce (Plan Observed)
open Reduce.Decision (bit decode)

structure Decision {Q : Type} (M : Binary.Machine Q) (α : Type) where
  table : Rules α
  plan : Plan α
  initial : Binary.Config Q → Counter.Cfg α
  roots : List α
  work : ℕ → ℕ → ℕ
  certified : plan.Valid table roots
  active : ∀ c, plan.Active table (initial c)
  zero : ∀ c, (initial c).pos = 0
  small : ∀ c, (initial c).data.length ≤ 12*Poly.size c+8
  ends : ∀ c, Plan.Ends table (initial c)
  halts : ∀ c, Halts table.tick (initial c) ↔ Halts M.step c
  complete : ∀ {c d t}, runFor M.step t c = some d → M.step d = none →
    ∃ k, (initial c).data.length+k+1 ≤ work (Poly.size c) t ∧
      (k%2 = 0 ↔ d.tape.read = true) ∧ runFor table.tick k (initial c) = some ⟨3,[]⟩

namespace Decision

variable {Q α : Type} {M : Binary.Machine Q} (D : Decision M α) (c : Binary.Config Q)

def rules := D.plan.rules D.table
def layout := frame D.rules
def start := D.plan.convert D.table (D.initial c)
def word := D.layout.input 0 (D.start c)
def cells := length D.layout.scale 0 (D.initial c).data.length 0
def image := Dense.image D.rules 0 (D.start c)
def file := Dense.fileWord D.rules 0 (D.start c)

theorem word_length : (D.word c).length = D.cells c := by
  rw [word,layout,start,input_length,Plan.convert,cells]
  simp only [length_map,D.zero]
  rfl

theorem first_bit : (D.word c).head? = some true := D.layout.first_bit _ _

theorem exported : D.file c = D.word c ++ replicate (Compact.Buffer.padding (D.cells c)) false :=
  by rw [← D.word_length]; exact Dense.exported _ _ _

theorem exported_size : (D.image c).output.size = (D.cells c+7)/8 := by
  have hh := congrArg List.length (D.exported c)
  change (Compact.Buffer.unpack (D.image c).output).length = _ at hh
  rw [Compact.Buffer.unpack_length,length_append,length_replicate,D.word_length,
    Compact.Buffer.padding] at hh
  omega

theorem padding : Compact.Padding.More (Binary.input .L (D.word c)) (Binary.input .L (D.file c)) :=
  Dense.padding 0 D.rules _

theorem file_halts (r : Route) :
    Halts r.tm.step (Binary.input .L (D.file c)) ↔ Halts M.step c :=
  (D.certified.binary_frame 0 (D.active c) D.layout r (D.padding c)).trans (D.halts c)

theorem measures (r : Route) {k : ℕ}
    (hk : runFor D.table.tick k (D.initial c) = some ⟨3,[]⟩) :
    Observed r (D.file c) (Poly.finalGap D.layout.scale k) (Compact.totalD D.layout.scale k) := by
  have hh := D.certified.measures_frame 0 (D.active c) D.layout r hk (D.padding c)
  dsimp only at hh
  rw [Nat.zero_add] at hh
  exact hh

theorem file_universal (r : Route) :
    (eval r.tm.step (Binary.input .L (D.file c))).map (fun z => Poly.read (Result.gap z.tape)) =
      (eval M.step c).map (fun d => d.tape.read) ∧
    (tally r.tm.step (Binary.input .L (D.file c))).map Poly.readD =
      (eval M.step c).map (fun d => d.tape.read) := by
  apply Reduce.read_bit M c r _ D.layout.scale (D.file_halts c r)
  intro d t ht hs
  obtain ⟨k,_,hb,hk⟩ := D.complete ht hs
  exact ⟨k,hb,D.measures c r hk⟩

def packets (fuel : ℕ) (timed : Bool) :=
  Dense.packets D.plan D.table (D.initial c) 0 decode fuel timed

theorem packets_correct (fuel : ℕ) (timed : Bool) :
    Plan.Accurate D.table (D.initial c) decode (D.file c) fuel timed (D.packets c fuel timed) :=
  correct 0 decode D.certified (D.active c) (D.padding c) (D.ends c) fuel timed

theorem output {fuel : ℕ} {timed : Bool} {a : Reduce.Report} (h : D.packets c fuel timed = some a) :
    (eval M.step c).map bit = Part.some a.output := by
  have hs := D.packets_correct c fuel timed
  rw [h,Plan.Accurate] at hs
  obtain ⟨_,_,hm,he,_⟩ := hs
  have hu := congrArg (Part.map Poly.read) (hm Route.base).1
  rw [Part.map_map,Part.map_some] at hu
  have hh := congrArg (Part.map Bool.toNat) ((D.file_universal c Route.base).1.symm.trans hu)
  rw [Part.map_map,Part.map_some] at hh
  rw [← he]
  exact hh

def period := 2^D.layout.depth

theorem linear : (D.file c).length ≤ 14*D.period*(Poly.size c+1)+12 := by
  have ha : D.layout.cells*(D.initial c).data.length ≤ D.period*(12*Poly.size c+8) :=
    Nat.mul_le_mul (Motion.Timing.cells_le _) (D.small _)
  rw [Nat.mul_add D.period _ 8,Nat.mul_left_comm D.period 12,Nat.mul_comm D.period 8] at ha
  have hl := D.layout.input_length 0 (D.start c)
  rw [start,Plan.convert] at hl
  simp only [length_map,D.zero,Nat.zero_mul,Nat.add_zero,Nat.pow_succ'] at hl
  rw [exported,length_append,length_replicate,word,Compact.Buffer.padding,Nat.mul_add (14*D.period),
    Nat.mul_one,Nat.mul_assoc 14]
  rw [start,Plan.convert]
  simp only [D.zero]
  unfold period at *
  omega

theorem file_time (r : Route) {t : ℕ} {d : Binary.Config Q}
    (hr : runFor M.step t c = some d) (hd : M.step d = none) :
    ∃ n, n ≤ 150*(D.work (Poly.size c) t*D.period)^2 ∧ r.Finishes (Binary.input .L (D.file c)) n := by
  obtain ⟨k,hk,_,hu⟩ := D.complete hr hd
  exact D.certified.frame_bound (D.active c) D.layout r hu (D.padding c) (D.zero c) hk

end Decision

end UTMs.Binary14.Dense

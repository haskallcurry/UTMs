module

public import UTMs.FourFive.Packet

/-!
# A finite word for a four-position rule table

The header is fixed by the rule table. The other cells are a positive
gap of low zeros, the closed gate, and the compressed queue. No blanks
occur between these regions.
-/

@[expose] public section

namespace UTMs.FourFive

open Sym List StateTransition
open Binary14.Compact (Frame Rules physical pair)

def code (b : Bool) : Bits := if b then [false,false] else [true]

def compress (w : Bits) : Bits := w.flatMap code

theorem expand (w : Bits) : stream false (compress w) = physical w := by
  induction w with
  | nil => rfl
  | cons b w h =>
    simp only [compress,stream,flatMap_cons,flatMap_append,physical] at *
    cases b <;> exact congrArg (fun l => _ :: true :: l) h

theorem compress_le (w : Bits) : (compress w).length ≤ 2*w.length := by
  induction w with
  | nil => exact le_rfl
  | cons b w h =>
    rw [compress,flatMap_cons,length_append,← compress,length_cons]
    have hb : (code b).length ≤ 2 := by cases b <;> decide
    omega

variable {α : Type} {T : Rules α} (P : Frame T) (c : Binary14.Counter.Cfg α)

def header := (register P.depth (true :: P.program.dropLast)).map high

def payload := compress (c.data.flatMap P.packet ++ replicate (c.pos*P.unitSize) false)

def input (g : ℕ) := header P ++ line g false (payload P c)

theorem no_blank (g : ℕ) : blank ∉ input P c g := by
  simp [input,header,line,mem_replicate]

theorem holds (g : ℕ) (hq : c.pos < 4) :
    Holds P (span g (payload P c)) c (start (input P c g)) := by
  refine ⟨hq,_,replicate (c.pos*P.unitSize) false, P.packed_input _,length_replicate,
    P.program.dropLast,g,false,payload P c,ends P,expand _,rfl,rfl⟩

theorem payload_bound : (payload P c).length ≤ (312*c.data.length+78*c.pos)*P.h := by
  unfold payload
  refine le_trans (compress_le _) ?_
  rw [length_append, length_replicate, Binary14.Counter.uniform_length
    (fun x => (P.packet_ok x).1), Frame.period, Frame.unitSize]
  apply le_of_eq
  rw [Nat.mul_add, Nat.add_mul]
  congr 1
  · rw [show 312 = 2*156 from rfl]; ac_rfl
  · rw [show 78 = 2*39 from rfl]; ac_rfl

variable [Nonempty α]

theorem correct (g : ℕ) (hq : c.pos < 4) :
    Halts step (start (input P c g)) ↔ Halts T.tick c :=
  (simulates P).halts_iff ⟨_, holds P c g hq⟩

theorem result {k q : ℕ} (g : ℕ) (hq : c.pos < 4)
    (hr : runFor T.tick k c = some ⟨q,[]⟩) :
    ∃ z ∈ eval step (start (input P c g)),
      measure z.tape = span g (payload P c) + k*(200*P.h) := by
  obtain ⟨_,hh,he⟩ := (holds P c g hq).many hr
  rw [reaches_eval he]
  exact hh.stop

end UTMs.FourFive

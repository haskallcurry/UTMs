module

public import UTMs.Binary14.Reduce.Run

/-!
# Effective inputs for the reduced numerical and decision programs

Class refinement is performed once per source table. With that table
fixed, the reduction merely substitutes fixed strings into the two
previous layouts. Byte alignment is also primitive recursive.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce

open List Primrec StateTransition

theorem append_padding : Primrec fun w : List Bool =>
    w ++ replicate (Compact.Buffer.padding w.length) false := by
  have hh : Primrec fun n => replicate n false :=
    (list_map list_range (const false).to₂).of_eq fun _ => by simp
  have hp : Primrec Compact.Buffer.padding :=
    nat_mod.comp (nat_sub.comp (const 8) (nat_mod.comp .id (const 8))) (const 8)
  exact list_append.comp .id (hh.comp (hp.comp list_length))

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (q : Q)

namespace Numeric

open Compact (physical phase)

variable (P : Compact.Frame (rules M))

def signalWord (x : Binary.Letter Q) :=
  physical (((Compact.first (Result.entry x)).map
    ((plan M).project (Compact.target M))).flatMap P.packet)

def pad (b : Bool) := physical (replicate (phase b * P.unitSize) false)

theorem payload (c : Binary.Config Q) :
    P.payload ((plan M).convert (Compact.target M) (start c)) =
      (Binary.middle c).flatMap (signalWord M P) ++
      (replicate ((Result.initial c).length - (Binary.middle c).length) .dummy).flatMap
        (signalWord M P) ++ pad M P c.tape.read := by
  rw [Result.initial_length]
  unfold Compact.Frame.payload Plan.convert start Compact.state Compact.row Result.initial
    signalWord pad
  simp only [physical,map_append,flatMap_append,flatMap_map,flatMap_assoc,map_flatMap]

theorem frame_primrec : Primrec fun w =>
    let c := Binary.input q w
    P.input (Compact.bias (2^P.scale) (Compact.letters c))
      ((plan M).convert (Compact.target M) (start c)) := by
  have hs : Primrec fun w => Compact.letters (Binary.input q w) :=
    (Result.initial_size_primrec q).of_eq fun _ => (Compact.letters_ok _).symm
  have hg := nat_add.comp ((Compact.bias_primrec (2^P.scale)).comp hs) (const 2)
  have hp : Primrec fun w => P.payload
      ((plan M).convert (Compact.target M) (start (Binary.input q w))) :=
    (Result.padded_primrec q (signalWord M P) (pad M P)).of_eq fun _ => (payload M P _).symm
  exact list_append.comp (const (pairs P.storeWord))
    (list_cons.comp (const false) (Result.queue_primrec.comp hg hp))

theorem word_primrec : Primrec fun w => word M (Binary.input q w) :=
  frame_primrec M q (rules M).frame

theorem file_primrec : Primrec fun w => fileWord M (Binary.input q w) :=
  (append_padding.comp (word_primrec M q)).of_eq fun w => by rw [word_length,exported]

/-- One reduced program works on all twelve tables. The same primitive
recursive file writer and gap decoder work for every index and argument. -/
theorem interpreter :
    ∃ (Q : Type) (M : Binary.Machine Q) (_ : DecidableEq Q) (q : Q)
      (w : ℕ → ℕ → List Bool) (read : ℕ → ℕ),
      Primrec₂ (fun i n => fileWord M (Binary.input q (w i n))) ∧ Primrec read ∧
      ∀ (r : Route) i n,
        (eval r.tm.step (Binary.input .L (fileWord M (Binary.input q (w i n))))).map
          (fun z => read (Result.gap z.tape)) =
          (Denumerable.ofNat Nat.Partrec.Code i).eval n := by
  classical
  obtain ⟨Q, N, q, w, d, hw, hd, he⟩ := Result.Stack.of_partrec universalEval_partrec
  refine ⟨Q,N,inferInstance,q,fun i n => w (Nat.pair i n),d ∘ Compact.readGap,
    (file_primrec N q).comp₂ (hw.comp₂ Primrec₂.natPair),hd.comp Compact.read_primrec,?_⟩
  intro r i n
  have ht := he (Nat.pair i n)
  rw [universalEval,Nat.unpair_pair] at ht
  change Part.map (d ∘ fun z : Config => Compact.readGap (Result.gap z.tape)) _ = _
  rw [← Part.map_map,file_universal,Part.map_map,ht]

end Numeric

namespace Decision

open Parity
open Poly (Control Cell direction init capacity initial)

variable (P : Compact.Frame (rules M))

def encode (x : Letter (Control Q) Cell) :=
  Compact.physical (((Gate.start x).map ((plan M).project (table M))).flatMap P.packet)

def data (b : Bool) (xs : List Bool) :=
  let s : Control Q := ⟨q,b,.check⟩
  encode M P (.head s false) ++
    xs.flatMap (fun x => encode M P (.body s (.record (init (direction M q b) (.bit .right x))))) ++
    (replicate (capacity xs.length) true).flatMap (fun _ => encode M P (.body s (.timer true)))

theorem payload (w : List Bool) :
    P.payload ((plan M).convert (table M) (initial M (Binary.input q w))) =
      data M q P (w.headD false) w.tail := by
  unfold Compact.Frame.payload Plan.convert initial Poly.config Controller.start Gate.initial
    Controller.row Poly.memory Poly.beginRow Poly.row Poly.load Poly.control Binary.input
    Tape.atRight Poly.ticks data encode
  simp only [map_nil,nil_append,Compact.phase,Bool.false_eq_true,↓reduceIte,Nat.zero_mul,
    replicate_zero,append_nil,flatMap_cons,map_append,length_map,flatMap_append,flatMap_map,
    Compact.physical_append,flatMap_assoc,map_flatMap]
  simp [Compact.physical,flatMap_assoc,capacity,append_assoc]
  rw [flatMap_replicate,flatMap_replicate]

theorem data_primrec (b : Bool) : Primrec (data M q P b) :=
  Poly.layout_primrec _ _ _

theorem frame_primrec : Primrec fun w =>
    P.input 0 ((plan M).convert (table M) (initial M (Binary.input q w))) := by
  have hh : Primrec fun w : List Bool => w.headD false :=
    (option_getD.comp list_head? (const false)).of_eq fun _ => headD_eq_head?_getD.symm
  have hp : Primrec fun w => P.payload ((plan M).convert (table M)
      (initial M (Binary.input q w))) := by
    apply (Primrec.cond hh ((data_primrec M q P true).comp list_tail)
      ((data_primrec M q P false).comp list_tail)).of_eq
    intro w
    rw [payload M q P]
    cases w.headD false <;> rfl
  exact list_append.comp (const (pairs P.storeWord))
    (list_cons.comp (const false) (Result.queue_primrec.comp (const 2) hp))

theorem word_primrec : Primrec fun w => word M (Binary.input q w) :=
  frame_primrec M q (rules M).frame

theorem file_primrec : Primrec fun w => fileWord M (Binary.input q w) :=
  (append_padding.comp (word_primrec M q)).of_eq fun w => by rw [word_length,exported]

end Decision

end UTMs.Binary14.Reduce

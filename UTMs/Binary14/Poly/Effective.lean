module

public import UTMs.Binary14.Poly.Bound

/-!
# Effective input and output

For a fixed source and starting state the first bit selects one of
two layouts. In each layout an arbitrary remaining bit is encoded by
one of two fixed record words. A repeated clock word follows the data.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List Primrec Parity

theorem read_primrec : Primrec read :=
  (Primrec.eq.comp (nat_mod.comp (nat_div.comp
    (Result.oddPart_primrec.comp (nat_sub.comp .id (const 3))) (const 156)) (const 2))
      (const 0)).decide.of_eq (by intro n; simp [read])

theorem readD_primrec : Primrec readD :=
  (Primrec.eq.comp (nat_mod.comp (nat_div.comp
    (Result.oddPart_primrec.comp (nat_sub.comp .id (const 1))) (const 256)) (const 2))
      (const 0)).decide.of_eq (by intro n; simp [readD])

theorem capacity_primrec : Primrec capacity := Result.pow_two.comp Result.ceiling_log_two

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (q : Q)

def encode (x : Letter (Control Q) Cell) :=
  Compact.physical ((Gate.start x).flatMap (target M).rules.packet)

def block (b : Bool) (x : Bool) :=
  encode M (.body ⟨q,b,.check⟩ (.record (init (direction M q b) (.bit .right x))))

def clock (b : Bool) := encode M (.body ⟨q,b,.check⟩ (.timer true))

def data (b : Bool) (xs : List Bool) :=
  encode M (.head ⟨q,b,.check⟩ false) ++ xs.flatMap (block M q b) ++
    (replicate (capacity xs.length) true).flatMap (fun _ => clock M q b)

theorem data_eq (w : List Bool) :
    (target M).rules.payload (initial M (Binary.input q w)) =
      data M q (w.headD false) w.tail := by
  unfold Compact.Rules.payload initial config Controller.start Gate.initial Controller.row
    memory beginRow row load control Binary.input Tape.atRight ticks data clock block encode
  simp only [map_nil,nil_append,Compact.phase,Bool.false_eq_true,↓reduceIte,Nat.zero_mul,
    replicate_zero,append_nil,flatMap_cons,map_append,length_map,flatMap_append,flatMap_map,
    Compact.physical_append,flatMap_assoc]
  simp [Compact.physical,flatMap_assoc,capacity,append_assoc]
  rw [flatMap_replicate,flatMap_replicate]

/-- A fixed header, two possible data blocks and a repeated clock block. -/
theorem layout_primrec (start timer : List Bool) (record : Bool → List Bool) :
    Primrec fun xs : List Bool =>
      start ++ xs.flatMap record ++
        (replicate (capacity xs.length) true).flatMap (fun _ => timer) := by
  have hp : Primrec fun n => (replicate n true).flatMap (fun _ => timer) := by
    have hr : Primrec fun n => (range n).flatMap (fun _ => timer) :=
      list_flatMap list_range (const timer).to₂
    exact hr.of_eq fun n => by simp [flatMap_def]
  exact list_append.comp (list_append.comp (const _)
    (list_flatMap .id ((dom_bool record).comp snd).to₂))
    (hp.comp (capacity_primrec.comp list_length))

theorem data_primrec (b : Bool) : Primrec (data M q b) :=
  layout_primrec _ _ _

theorem input_primrec : Primrec fun w => inputWord M (Binary.input q w) := by
  have hh : Primrec fun w : List Bool => w.headD false :=
    (option_getD.comp list_head? (const false)).of_eq fun _ => headD_eq_head?_getD.symm
  have hp : Primrec fun w => (target M).rules.payload (initial M (Binary.input q w)) := by
    apply (Primrec.cond hh ((data_primrec M q true).comp list_tail)
      ((data_primrec M q false).comp list_tail)).of_eq
    intro w
    rw [data_eq]
    cases w.headD false <;> rfl
  exact list_append.comp (const (pairs (target M).rules.storeWord))
    (list_cons.comp (const false) (Result.queue_primrec.comp (const 2) hp))

theorem complete_input (p : Route) :
    REComplete (fun w => Halts p.tm.step (Binary.input State.L w)) := by
  have h : (fun w => Halts p.tm.step (Binary.input State.L w)) =
      (fun w => Halts Binary14.machine.step (Binary.input State.L w)) :=
    funext fun _ => propext (p.equivalent _)
  rw [h]; exact Binary14.input_complete

end UTMs.Binary14.Poly

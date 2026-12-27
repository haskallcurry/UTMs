module

public import UTMs.Binary14.Solo.Bound
public import UTMs.Binary14.Reduce.Effective

/-!
# Effective file generation

For a fixed source the header is a constant for each starting
bit. A split after the first h records selects two possible
encodings of the remaining bits. Both use literal substitution.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List Primrec

theorem depth_primrec : Primrec depth := by
  apply (nat_div.comp (Result.log_two.comp (nat_sub.comp .id (const 1))) (const 2)).of_eq
  intro n
  exact Nat.log2_eq_log_two ▸ (Nat.log_pow_left 2 2 (n-1)).symm

theorem base_primrec : Primrec base := by
  apply (Result.pow_two.comp (nat_mul.comp (const 2) depth_primrec)).of_eq
  intro n
  exact (Nat.pow_mul 2 2 (depth n))

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (q : Q)

variable (P : Compact.Frame (rules M))

def encode (x : Token Q) :=
  Compact.physical (P.packet ((plan M).project (table M) x))

def data (b : Bool) (xs : List Bool) :=
  let s := Control.mk q b .pick
  let emit := fun v a => encode M P (.body s (init (Poly.direction M q b) (v,a)) .start)
  (Controller.heads s .start).flatMap (encode M P) ++
    if xs = [] then emit .spent true
    else (xs.take (base xs.length)).flatMap (fun x => emit (.bit .right x) true) ++
      (xs.drop (base xs.length)).flatMap (fun x => emit (.bit .right x) false)

theorem data_eq (w : List Bool) :
    P.payload ((plan M).convert (table M) (initial M (Binary.input q w))) =
      data M q P (w.headD false) w.tail := by
  let b := w.headD false
  let xs := w.tail
  let s := Control.mk q b .pick
  let us := mark (seed (xs.map (Poly.Value.bit .right)))
  let labels : List (Token Q) := Controller.heads s .start ++
    Controller.records s .start (us.map (init (Poly.direction M q b)))
  have he : (initial M (Binary.input q w)).data = labels := by
    simp [initial,config,load,Poly.load,Binary.input,Tape.atRight,labels,us,s,b,xs,control,
      Controller.start]
  rw [Compact.Frame.payload,Reduce.Plan.convert]
  dsimp only
  rw [he,show (initial M (Binary.input q w)).pos = 0 from rfl,Nat.zero_mul,replicate_zero,append_nil]
  have hl : Compact.physical ((labels.map ((plan M).project (table M))).flatMap P.packet)
      = labels.flatMap (encode M P) := by
    simp only [Compact.physical,flatMap_map,flatMap_assoc]
    rfl
  rw [hl]
  change labels.flatMap (encode M P) = data M q P b xs
  simp only [labels,Controller.records,flatMap_append,flatMap_map,data,us,s]
  by_cases hx : xs = []
  · rw [hx]
    have he : mark (seed []) = [(.spent,true)] := rfl
    simp only [map_nil,he,flatMap_cons,flatMap_nil,append_nil,↓reduceIte]
  · have hn : (xs.map (Poly.Value.bit .right)).isEmpty = false := by simp [hx]
    simp only [seed,hn,Bool.false_eq_true,↓reduceIte,hx,mark,length_map,← map_take,← map_drop,
      flatMap_append,flatMap_map]

theorem data_primrec (b : Bool) : Primrec (data M q P b) := by
  have ha := base_primrec.comp (list_length (α := Bool))
  let s := Control.mk q b .pick
  let emit := fun v a => encode M P (.body s (init (Poly.direction M q b) (v,a)) .start)
  exact list_append.comp (const ((Controller.heads s .start).flatMap (encode M P)))
    (Primrec.ite (Primrec.eq.comp .id (const [])) (const (emit .spent true))
      (list_append.comp
        (list_flatMap (list_take.comp ha .id)
          ((dom_bool (fun x => emit (.bit .right x) true)).comp snd).to₂)
        (list_flatMap (list_drop.comp ha .id)
          ((dom_bool (fun x => emit (.bit .right x) false)).comp snd).to₂)))

theorem frame_primrec : Primrec fun w =>
    P.input 0 ((plan M).convert (table M) (initial M (Binary.input q w))) := by
  have hh : Primrec fun w : List Bool => w.headD false :=
    (option_getD.comp list_head? (const false)).of_eq fun _ => headD_eq_head?_getD.symm
  have hp : Primrec fun w => P.payload ((plan M).convert (table M)
      (initial M (Binary.input q w))) := by
    apply (Primrec.cond hh ((data_primrec M q P true).comp list_tail)
      ((data_primrec M q P false).comp list_tail)).of_eq
    intro w
    rw [data_eq M q P]
    cases w.headD false <;> rfl
  exact list_append.comp (const (pairs P.storeWord))
    (list_cons.comp (const false) (Result.queue_primrec.comp (const 2) hp))

theorem word_primrec : Primrec fun w => word M (Binary.input q w) :=
  frame_primrec M q (rules M).frame

theorem file_primrec : Primrec fun w => fileWord M (Binary.input q w) :=
  (Reduce.append_padding.comp (word_primrec M q)).of_eq fun w => by rw [word_length,exported]

end UTMs.Binary14.Solo

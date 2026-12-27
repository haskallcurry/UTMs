module

public import UTMs.FourFive.Universal
public import UTMs.Computability.Halting

/-!
# Primitive recursive inputs with a fixed program register
-/

@[expose] public section

namespace UTMs.FourFive

open Sym List Primrec
open Binary14.Compact (target phase first state row)
open Binary14.Reduce.Numeric (plan)
open Binary14.Dense.Numeric (layout)
open Binary14.Result (entry initial initial_length padded_primrec initial_size_primrec)

noncomputable instance : Primcodable Sym := Primcodable.ofEquiv _ (Fintype.equivFin Sym)
noncomputable instance : Primcodable State := Primcodable.ofEquiv _ (Fintype.equivFin State)

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (q : Q)

def signal (x : Binary.Letter Q) :=
  compress (((first (entry x)).map ((plan M).project (target M))).flatMap (layout M).packet)

def pad (b : Bool) := compress (replicate (phase b * (layout M).unitSize) false)

theorem payload_layout (c : Binary.Config Q) :
    payload (layout M) (seed M c) =
      (Binary.middle c).flatMap (signal M) ++
      (replicate ((initial c).length - (Binary.middle c).length) .dummy).flatMap (signal M) ++
      pad M c.tape.read := by
  rw [initial_length]
  unfold payload seed Binary14.Reduce.Plan.convert Binary14.Reduce.Numeric.start
    state row initial signal pad
  simp only [compress,map_append,flatMap_append,flatMap_map,flatMap_assoc,map_flatMap]

theorem payload_primrec :
    Primrec fun w => payload (layout M) (seed M (Binary.input q w)) :=
  (padded_primrec q (signal M) (pad M)).of_eq fun _ => (payload_layout M _).symm

theorem line_primrec : Primrec₂ fun g w => line g false w := by
  have hh : Primrec fun n => replicate n (low false) :=
    (list_map list_range (const (low false)).to₂).of_eq fun _ => by simp
  have hl : Primrec (List.map low) := list_map .id ((dom_bool low).comp snd).to₂
  exact (list_append.comp (hh.comp (nat_add.comp fst (const 1)))
    (list_cons.comp (const (high false)) (hl.comp snd))).to₂

theorem word_primrec : Primrec fun w => word M (Binary.input q w) := by
  have hp := payload_primrec M q
  have hw : Primrec fun w => width (layout M).h (initial (Binary.input q w)).length :=
    nat_mul.comp (nat_add.comp (nat_mul.comp (const 54) (initial_size_primrec q)) (const 1))
      (const (100*(layout M).h))
  have hg := nat_sub.comp hw (nat_add.comp (list_length.comp hp) (const 2))
  exact list_append.comp (const (header (layout M))) (line_primrec.comp hg hp)

theorem start_primrec : Primrec start :=
  Cfg.primrec_mk (const State.A) (const []) (const blank) .id

end UTMs.FourFive

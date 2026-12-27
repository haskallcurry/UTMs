module

public import UTMs.Binary14.Readback.Arithmetic

/-!
# The boundary reader is primitive recursive

The only external coding needed is any primitive recursive coding of
the source states. The two intermediate types here are finite.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List Primrec

variable {Q : Type} [Primcodable Q]

noncomputable instance : Fintype Record :=
  let _ := Fintype.ofList cells cells_all
  Fintype.ofInjective Cell.record (by intro a b h; cases h; rfl)

noncomputable instance : Primcodable Record := Primcodable.ofEquiv _ (Fintype.equivFin _)

theorem selected_primrec : Primrec selected :=
  list_map (Observe.filter_primrec Record.pick)
    ((dom_finite fun r : Record => r.data.value).comp snd).to₂

theorem side_primrec (d : Dir) : Primrec fun m => stack d (content m) := by
  simp only [stack,content,filterMap_map]
  exact Observe.filterMap_primrec (dom_finite _)

theorem assemble_primrec : Primrec₂ (assemble (Q := Q)) := by
  have hc : Primrec fun z : (Q × Bool × Bool) × List Record =>
      (⟨z.1.1,stack .left (content z.2),z.1.2.1,stack .right (content z.2)⟩ : Binary.Config Q) :=
    Cfg.primrec_mk (fst.comp fst) ((side_primrec _).comp snd)
      (fst.comp (snd.comp fst)) ((side_primrec _).comp snd)
  exact (hc.pair (apply_three (f := distance) distance_primrec (snd.comp (snd.comp fst))
    (list_length.comp snd) (selected_primrec.comp snd))).to₂

theorem decode_primrec [Primcodable (Token Q)] [Finite (Token Q)] :
    Primrec (decode (Q := Q)) := by
  have hh : Primrec fun xs : List (Token Q) => xs.head?.bind headAt :=
    (option_bind₁ (dom_finite _)).comp list_head?
  have hd : Primrec (filterMap (recordAt (Q := Q))) :=
    Observe.filterMap_primrec (dom_finite _)
  exact option_map hh (assemble_primrec.comp snd (hd.comp fst)).to₂

theorem reader_primrec [DecidableEq Q] (M : Binary.Machine Q) : Primrec₂ (reader M) := by
  let T := (target M).rules
  let f : Token Q → Fin T.size := fun x => ⟨T.number x,T.bound x⟩
  let _ := Fintype.ofInjective f (by
    intro x y he
    have h : T.number x = T.number y := congrArg Fin.val he
    exact Option.some.inj ((T.recover x).symm.trans ((congrArg T.label h).trans (T.recover y))))
  let _ : Primcodable (Token Q) := Primcodable.ofEquiv _ (Fintype.equivFin _)
  have ht : Primrec Observe.trim :=
    list_reverse.comp ((list_dropWhile (dom_bool (!·))).comp list_reverse)
  have hb : Primrec fun z : Bool × List Bool =>
      if z.1 then z.2.drop (2^(T.depth+1)+4) else z.2 :=
    Primrec.ite (Primrec.eq.comp fst (const true)) (list_drop.comp (const _) snd) snd
  exact (decode_primrec.comp ((T.data_primrec (outside M)).comp (ht.comp hb))).to₂

end UTMs.Binary14.Poly

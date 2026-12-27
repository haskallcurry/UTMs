module

public import UTMs.Binary14.Observe.Trace

/-!
# The boundary reader is primitive recursive

The source control states have any fixed primitive recursive coding.
The finite packet and letter alphabets admit such codings internally.
-/

@[expose] public section

namespace UTMs.Binary14.Observe

open List Primrec Result Counter

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem filterMap_primrec {f : α → Option β} (hf : Primrec f) :
    Primrec (List.filterMap f) := by
  let push (z : α × List β) : List β := Option.casesOn (f z.1) z.2 (fun b => b :: z.2)
  have hp : Primrec push :=
    option_casesOn (hf.comp fst) snd (list_cons.comp snd (snd.comp fst)).to₂
  have he : Primrec fun xs : List α => xs.foldr (fun a bs => push (a, bs)) [] :=
    list_foldr .id (const []) (hp.comp snd).to₂
  apply he.of_eq
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [foldr_cons, ih, filterMap_cons]
    unfold push
    cases f x <;> rfl

theorem filter_primrec [Finite α] (p : α → Bool) : Primrec (List.filter p) := by
  rw [← filterMap_eq_filter]
  exact filterMap_primrec (dom_finite _)

theorem chunks_primrec (k : ℕ) : Primrec (chunks k) :=
  list_map (list_range.comp (nat_div.comp list_length (const k)))
    (list_take.comp (const k) (list_drop.comp (nat_mul.comp (const k) snd) fst)).to₂

theorem queueSide_primrec (k : ℕ) : Primrec₂ (queueSide k) := by
  have h : Primrec fun p : Bool × List Bool =>
      bif p.1 then ((p.1 :: p.2).drop k).tail else p.2 :=
    Primrec.cond fst (list_tail.comp (list_drop.comp (const k) (list_cons.comp fst snd))) snd
  change Primrec (fun p : Bool × List Bool => queueSide k p.1 p.2)
  exact h.of_eq fun ⟨b, _⟩ => by cases b <;> rfl

theorem bits_primrec : Primrec bits :=
  list_reverse.comp ((list_dropWhile (dom_bool (!·))).comp
    (list_reverse.comp (list_tail.comp (list_dropWhile .id))))

theorem unpack_primrec (n : ℕ) : Primrec (unpack n) := by
  have hb : Primrec fun xs : List Bool => !xs.headD false :=
    ((dom_bool (!·)).comp (option_getD.comp list_head? (const false))).of_eq
      fun _ => by rw [headD_eq_head?_getD]
  exact list_map (chunks_primrec _) (hb.comp snd).to₂

theorem label_primrec (T : Table α) : Primrec (readLabel T) := by
  have hs : Primrec (samples T) :=
    list_map (const (range T.r))
      (option_getD.comp (list_getElem?.comp fst (nat_add.comp (const T.before)
        (nat_mul.comp (const 16) snd))) (const false)).to₂
  exact list_getElem?.comp (const T.letters)
    (list_length.comp ((filter_primrec (!·)).comp hs))

variable {Q : Type} [Primcodable Q]

def headerState : Binary.Letter Q → Option Q
  | .broadcast q .header => some q
  | _ => none

theorem summary_primrec [Primcodable (Binary.Letter Q)] [Finite (Binary.Letter Q)] :
    Primrec₂ (summary (Q := Q)) := by
  have hh : Primrec fun xs : List (Binary.Letter Q) => xs.head?.bind headerState :=
    (option_bind₁ (dom_finite _)).comp list_head?
  have hl := list_length.comp ((filter_primrec (onLeft (Q := Q))).comp list_tail)
  have hr := list_length.comp ((filter_primrec (mark (Q := Q))).comp list_tail)
  have h : Primrec fun z : Bool × List (Binary.Letter Q) =>
      (z.2.head?.bind headerState).map fun q =>
        (q, (z.2.tail.filter onLeft).length, z.1, (z.2.tail.filter mark).length) :=
    option_map (hh.comp snd) (snd.pair ((hl.comp (snd.comp fst)).pair
      ((fst.comp fst).pair (hr.comp (snd.comp fst))))).to₂
  change Primrec (fun p : Bool × List (Binary.Letter Q) => summary p.1 p.2)
  apply h.of_eq
  rintro ⟨b, xs⟩
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases x with
    | broadcast _ k => cases k <;> rfl
    | _ => rfl

theorem read_primrec [DecidableEq Q] (M : Binary.Machine Q) : Primrec₂ (read M) := by
  let T := target M
  let _ := Fintype.ofList (Binary.alphabet M) (Binary.alphabet_complete M)
  let _ : Primcodable (Binary.Letter Q) := Primcodable.ofEquiv _ (Fintype.equivFin _)
  let _ := Fintype.ofList T.letters T.covers
  let _ : Primcodable (Item (Binary.Letter Q)) := Primcodable.ofEquiv _ (Fintype.equivFin _)
  have hq := (unpack_primrec (Words.half T.costExp)).comp (bits_primrec.comp
    ((queueSide_primrec (2^(Words.depth T.costExp + 1))).comp fst snd))
  have hn := nat_div.comp (nat_mod.comp (list_length.comp hq) (const T.period)) (const T.unitSize)
  have hb : Primrec (fun n : ℕ => n == 9) :=
    (Primrec.eq.comp .id (const 9)).decide.of_eq (by intro n; apply Bool.eq_iff_iff.mpr; simp)
  have hp := (filterMap_primrec (label_primrec T)).comp ((chunks_primrec T.period).comp hq)
  have hf := (filterMap_primrec (dom_finite (firstLetter (α := Binary.Letter Q)))).comp hp
  exact (summary_primrec.comp (hb.comp hn) ((filter_primrec Binary.real).comp hf)).to₂

end UTMs.Binary14.Observe

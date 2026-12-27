module

public import UTMs.Binary13.Universal
public import UTMs.Binary14.Solo.Effective

/-!
# An effective translation with a fixed program

Only two choices of the header are needed for a fixed source state.
The stack begins with a constant spent record or the two pieces of
the source tape obtained by splitting at the largest clock size.
Each piece is encoded by substituting fixed binary words.
-/

@[expose] public section

namespace UTMs.Binary13

open List Primrec Binary14

theorem Period.input_primrec (P : Period) : Primrec P.input :=
  list_append.comp (const (pairs (program P.d 0 (code P.groups))))
    (list_cons.comp (const false) (list_append.comp (const (replicate 2 true))
      (list_cons.comp (const false) .id)))

namespace Modulo

variable {α σ : Type} {C : Solo.Controller σ α} (D : Hardware C) (s : σ)

def encode (x : Item α) :=
  D.write (Plan.idle D.r 0 (.start (state s)) (.left x) (.right x))

def head :=
  token true ++ D.write (Plan.idle D.r 0 (.start (state s)) .head .corner ++
    Plan.bay D.r (.start (state s)) [])

def tail :=
  ((Controller.clock D.r).map Sum.inr).flatMap (encode D s) ++
    D.word (Plan.put (.start (state s)) .tail)

def body (x : α) := encode D s (.inl (zero x))

def bits (xs : List α) :=
  token true ++ row D s 0 ((payload D xs).map (fun x => (x,0)))

theorem bits_eq (xs : List α) :
    bits D s xs = head D s ++ xs.flatMap (body D s) ++ tail D s := by
  simp only [bits,row,Plan.layout,Plan.line,Plan.rack,payload,Controller.data,head,tail,encode,
    Device.write,map_append,flatMap_append,flatMap_map,flatMap_cons,flatMap_nil,append_nil,
    append_assoc,flatMap_assoc]
  rfl

end Modulo

namespace Stack

variable {Q : Type} {M : Binary.Machine Q} (D : Hardware M) (q : Q)

def encode (b : Bool) (x : Poly.Value) (a : Bool) :=
  Modulo.body D ⟨q,b,.pick⟩ (Solo.init (Poly.direction M q b) (x,a))

def chunks (b : Bool) (xs : List Bool) :=
  if xs = [] then encode D q b .spent true
  else (xs.take (Solo.base xs.length)).flatMap (fun x => encode D q b (.bit .right x) true) ++
    (xs.drop (Solo.base xs.length)).flatMap (fun x => encode D q b (.bit .right x) false)

def pieces (b : Bool) (xs : List Bool) :=
  Modulo.head D ⟨q,b,.pick⟩ ++ chunks D q b xs ++ Modulo.tail D ⟨q,b,.pick⟩

def payload (c : Binary.Config Q) :=
  Modulo.bits D (Solo.control c) (records M c (Solo.load c))

theorem payload_eq (w : List Bool) :
    payload D (Binary.input q w) = pieces D q (w.headD false) w.tail := by
  rw [payload,Modulo.bits_eq]
  let xs := w.tail
  let b := w.headD false
  let us := Solo.mark (Solo.seed (xs.map (Poly.Value.bit .right)))
  have he : Solo.load (Binary.input q w) = us := rfl
  change Modulo.head D ⟨q,b,.pick⟩ ++ _ ++ Modulo.tail D ⟨q,b,.pick⟩ = _
  rw [records,he]
  simp only [us,b,xs,pieces,chunks,encode,flatMap_map,Solo.control,Binary.input,Tape.atRight]
  by_cases hx : w.tail = []
  · rw [hx]
    have hm : Solo.mark (Solo.seed []) = [(.spent,true)] := rfl
    simp only [map_nil,hm,flatMap_cons,flatMap_nil,append_nil,↓reduceIte]
  · have hn : (w.tail.map (Poly.Value.bit .right)).isEmpty = false := by
      rw [isEmpty_map,isEmpty_eq_false_iff]; exact hx
    simp only [Solo.seed,hn,Bool.false_eq_true,↓reduceIte,hx,Solo.mark,length_map,← map_take,
      ← map_drop,flatMap_append,flatMap_map]

theorem pieces_primrec (b : Bool) : Primrec (pieces D q b) := by
  have ha := Solo.base_primrec.comp (list_length (α := Bool))
  have hc : Primrec (chunks D q b) := Primrec.ite (Primrec.eq.comp .id (const []))
    (const (encode D q b .spent true))
    (list_append.comp
      (list_flatMap (list_take.comp ha .id)
        ((dom_bool (fun x => encode D q b (.bit .right x) true)).comp snd).to₂)
      (list_flatMap (list_drop.comp ha .id)
        ((dom_bool (fun x => encode D q b (.bit .right x) false)).comp snd).to₂))
  exact list_append.comp (list_append.comp (const _) hc) (const _)

theorem payload_primrec : Primrec fun w => payload D (Binary.input q w) := by
  have hh : Primrec fun w : List Bool => w.headD false :=
    (option_getD.comp list_head? (const false)).of_eq fun _ => headD_eq_head?_getD.symm
  apply (Primrec.cond hh ((pieces_primrec D q true).comp list_tail)
    ((pieces_primrec D q false).comp list_tail)).of_eq
  intro w
  rw [payload_eq]
  cases w.headD false <;> rfl

theorem word_primrec : Primrec fun w => word D (Binary.input q w) :=
  D.period.input_primrec.comp (payload_primrec D q)

end Stack

theorem word_primrec {Q : Type} (M : Binary.Machine Q) (q : Q) :
    Primrec fun w => word M (Binary.input q w) := Stack.word_primrec _ q

end UTMs.Binary13

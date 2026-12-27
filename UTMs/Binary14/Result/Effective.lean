module

public import UTMs.Binary14.Result.Arithmetic
public import UTMs.Binary14.Result.Universal

/-!
# Primitive recursive input translation

The source machine and its entry state are fixed. Each source letter
contributes a constant word to the data. The number of right-stack
letters, the initial gap and the amount of padding depend only on the
number represented by the source bits to the right of the head.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open List Primrec Binary.Letter Binary.Kind

private theorem repeat_block {α : Type} (x : α) (f : α → List Bool) :
    Primrec fun n => (replicate n x).flatMap f := by
  have h : Primrec fun n => (range n).flatMap (fun _ => f x) :=
    list_flatMap list_range (const (f x)).to₂
  apply h.of_eq
  intro n
  simp [flatMap_def]

private theorem ones : Primrec fun n => replicate n true := by
  have h : Primrec fun n => (range n).map fun _ => true :=
    list_map list_range (const true).to₂
  exact h.of_eq fun n => by simp

theorem queue_primrec : Primrec₂ queue :=
  (list_append.comp (ones.comp fst)
    (list_cons.comp (const false) (list_append.comp snd (const [false])))).to₂

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

def encodeLetter (x : Binary.Letter Q) :=
  let T := target M
  Words.data (Words.half T.costExp) ((block false (entry x)).flatMap T.packet)

def padBits (b : Bool) :=
  let T := target M
  Words.data (Words.half T.costExp) (replicate (Expansion.phase b * T.unitSize) false)

theorem payload_layout (c : Binary.Config Q) :
    Encoding.payload (target M) (state c.tape.read (initial c)) =
      (Binary.middle c).flatMap (encodeLetter M) ++
      (replicate ((initial c).length - (Binary.middle c).length) dummy).flatMap (encodeLetter M) ++
      padBits M c.tape.read := by
  rw [initial_length]
  unfold Encoding.payload state row initial encodeLetter padBits
  simp only [Words.data, map_append, flatMap_append, flatMap_map, flatMap_assoc]

omit [DecidableEq Q] in
theorem middle_length (q : Q) (w : List Bool) :
    (Binary.middle (Binary.input q w)).length = Binary.number w.tail + 2 := by
  simp only [Binary.middle, Binary.input, Tape.atRight, Binary.cells, Binary.number, length_append,
    length_cons, length_nil, length_replicate]
  omega

omit [DecidableEq Q] in
theorem middle_primrec (q : Q) (f : Binary.Letter Q → List Bool) :
    Primrec fun w => (Binary.middle (Binary.input q w)).flatMap f := by
  simp only [Binary.middle, Binary.input, Tape.atRight, Binary.cells, Binary.number, replicate_zero,
    append_nil, flatMap_append, flatMap_cons, flatMap_nil]
  exact list_append.comp
    (list_append.comp (const _) ((repeat_block _ _).comp (Binary.number_primrec.comp list_tail)))
    (const _)

theorem inputWord_primrec (q : Q) :
    Primrec fun w => inputWord M (Binary.input q w) := by
  have hm : Primrec fun w => (Binary.middle (Binary.input q w)).length :=
    (nat_add.comp (Binary.number_primrec.comp list_tail) (const 2)).of_eq
      fun _ => (middle_length _ _).symm
  have hi : Primrec fun w => (initial (Binary.input q w)).length :=
    (pow_two.comp (ceiling_log_two.comp hm)).of_eq fun _ => (initial_length _).symm
  have hg := nat_add.comp (nat_mul.comp (const (target M).cells) (nat_mul.comp (const 496) hi))
    (const 2)
  have hh : Primrec fun w : List Bool => w.headD false :=
    (option_getD.comp list_head? (const false)).of_eq fun _ => headD_eq_head?_getD.symm
  have hp : Primrec fun w => Encoding.payload (target M)
      (state (Binary.input q w).tape.read (initial (Binary.input q w))) :=
    (list_append.comp
      (list_append.comp (middle_primrec q (encodeLetter M))
        ((repeat_block dummy (encodeLetter M)).comp (nat_sub.comp hi hm)))
      ((dom_bool (padBits M)).comp hh)).of_eq fun _ => (payload_layout M _).symm
  exact list_append.comp (const (pairs (Encoding.program (target M))))
    (list_cons.comp (const false) (queue_primrec.comp hg hp))

end UTMs.Binary14.Result

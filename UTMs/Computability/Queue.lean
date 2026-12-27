module

public import UTMs.Binary.Compiler
public import UTMs.Computability.Partrec

/-!
# Effectiveness of the binary input encoding

With the source machine fixed, every symbol block is constant. On a
rightward input word the only variable stack length is the number
represented by the bits strictly to the right of the head.
-/

@[expose] public section

namespace UTMs.Binary

open List Primrec Letter Kind

theorem number_primrec : Primrec number := by
  let f := fun (bs : List Bool) => bs.foldr (fun b n => 2*n + b.toNat) 0
  have hf : Primrec f :=
    list_foldr .id (const 0)
      (nat_add.comp (nat_double.comp (snd.comp snd)) ((dom_bool Bool.toNat).comp (fst.comp snd))).to₂
  apply hf.of_eq
  intro bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    change 2*f bs + b.toNat = 2*number bs + b.toNat
    rw [ih]

private theorem repeated {α : Type} (w : α) (block : α → List Bool) :
    Primrec fun n => (replicate n w).flatMap block := by
  have h : Primrec fun n => (range n).flatMap (fun _ => block w) :=
    list_flatMap list_range (const (block w)).to₂
  apply h.of_eq
  intro n
  simp [List.flatMap_def]

variable {Q : Type} [DecidableEq Q] (M : Machine Q) (q : Q)

/-- For each fixed scanned bit, the input queue consists of a header,
a variable number of identical right-stack blocks and a trailer. -/
theorem queue_tail_primrec (b : Bool) :
    Primrec (fun bs => queue M (⟨q, [], b, bs⟩ : Config Q)) := by
  simp only [queue, Machine.fetch, Genera.Grammar.forward, initial, cells, number,
    replicate_zero, append_nil, flatMap_append, flatMap_cons, flatMap_nil]
  by_cases h : M.table q b = none
  · simp only [ite_eq_left h]; exact const _
  · simp only [ite_eq_right h]
    exact list_append.comp
      (list_append.comp (const _) ((repeated _ _).comp number_primrec)) (const _)

/-- The input translator is primitive recursive, including on the empty word. -/
theorem queue_primrec : Primrec (fun w => queue M (input q w)) := by
  have hh : Primrec fun w : List Bool => w.headD false :=
    (option_getD.comp list_head? (const false)).of_eq fun _ => headD_eq_head?_getD.symm
  have hf := Primrec.cond hh ((queue_tail_primrec M q true).comp list_tail)
    ((queue_tail_primrec M q false).comp list_tail)
  apply hf.of_eq
  intro w
  unfold input Tape.atRight
  cases w.headD false <;> rfl

end UTMs.Binary

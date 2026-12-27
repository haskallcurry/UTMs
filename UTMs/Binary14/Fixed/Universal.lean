module

public import UTMs.Binary14.Fixed.Words

/-!
# An explicit universal family with a single numerical parameter

The three binary words are closed definitions. A primitive recursive
map on arbitrary finite words reduces the original machine to this
family while preserving its raw output run length.
-/

@[expose] public section

namespace UTMs.Binary14.Fixed

open StateTransition State Result

/-- Recover the inner run length from the outer one. -/
def read := extract ∘ Repeat.read

theorem read_primrec : Primrec read := extract_primrec.comp Repeat.read_primrec

theorem input_primrec : Primrec input :=
  Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const u)
    (Repetition.copies_primrec v)) (Primrec.const w)

/-- This uses exactly the 14-state table itself as the inner program.
Every finite word is allowed, including the empty word. -/
theorem self_simulation (xs : List Bool) :
    compute read (input (Repeat.count xs)) = compute id xs := by
  have he := congrArg (Part.map extract) (left_output machine L xs)
  change Part.map extract (compute Repeat.read
    (Repeat.word source (reflect (Repeat.start xs)))) = _ at he
  rw [shape, compute, Part.map_map, Part.map_map] at he
  have hg : extract ∘ (answer ∘ reflect) = (fun c : Config => gap c.tape) :=
    funext extract_eq
  rw [hg] at he
  exact he

theorem halts (xs : List Bool) :
    Halts machine.step (Binary.input L (input (Repeat.count xs))) ↔
      Halts machine.step (Binary.input L xs) := by
  change (compute read (input (Repeat.count xs))).Dom ↔ (compute id xs).Dom
  rw [self_simulation]

theorem complete : REComplete (fun k => Halts machine.step (Binary.input L (input k))) := by
  have h := input_complete.re
  unfold REPred at h
  exact input_complete.transfer (h.comp input_primrec.to_comp) Repeat.count_primrec
    (fun xs => (halts xs).symm)

theorem translate (d : ℕ → ℕ) (xs : List Bool) :
    compute (d ∘ read) (input (Repeat.count xs)) = compute d xs := by
  have h := congrArg (Part.map d) (self_simulation xs)
  rw [compute, compute, Part.map_map, Part.map_map] at h
  exact h

/-- Explicit copy count for every finite source and initial configuration. -/
def index {α : Type} [DecidableEq α] (T : Binary.Machine α) (c : Binary.Config α) :=
  Repeat.count (Result.inputWord T c)

def decode := readGap ∘ read

theorem decode_primrec : Primrec decode := readGap_primrec.comp read_primrec

theorem index_primrec {α : Type} [DecidableEq α] (T : Binary.Machine α) (q : α) :
    Primrec fun xs => index T (Binary.input q xs) :=
  Repeat.count_primrec.comp (Result.inputWord_primrec T q)

variable {r : State} (hr : r = C ∨ r = L ∨ r = M)
include hr in
/-- The very same words and readout work for all three choices of return. -/
theorem universal {α : Type} [DecidableEq α] (T : Binary.Machine α) (c : Binary.Config α) :
    (eval (variant r).step (Binary.input L (input (index T c)))).map
      (fun z => decode (gap z.tape)) = (eval T.step c).map answer :=
  (Variant.same_result hr _ (decode ∘ gap)).trans
    ((translate readGap (Result.inputWord T c)).trans (Result.universal T c))

include hr in
theorem variant_complete :
    REComplete (fun k => Halts (variant r).step (Binary.input L (input k))) := by
  have he : (fun k => Halts (variant r).step (Binary.input L (input k))) =
      (fun k => Halts machine.step (Binary.input L (input k))) :=
    funext fun _ => propext (Variant.equivalent hr _)
  rw [he]; exact complete

/-- Only the copy count varies with the program index and the argument. -/
theorem interpreter :
    ∃ (count : ℕ → ℕ → ℕ) (out : ℕ → ℕ), Primrec₂ count ∧ Primrec out ∧
      ∀ s, s = C ∨ s = L ∨ s = M → ∀ i n,
        (eval (variant s).step (Binary.input L (u ++ copies (count i n) v ++ w))).map
          (fun z => out (gap z.tape)) = (Denumerable.ofNat Nat.Partrec.Code i).eval n := by
  obtain ⟨write, d, hw, hd, _, he⟩ := Result.interpreter
  refine ⟨fun i n => Repeat.count (write i n), d ∘ read, Repeat.count_primrec.comp₂ hw,
    hd.comp read_primrec, ?_⟩
  intro s hs i n
  exact (Variant.same_result hs _ ((d ∘ read) ∘ gap)).trans
    ((translate d (write i n)).trans (he i n))

end UTMs.Binary14.Fixed

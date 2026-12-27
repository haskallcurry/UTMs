module

public import UTMs.Binary14.Fixed.Gap
public import UTMs.Binary14.Observe.Output

/-!
# Universal computation with a single event counter as readout

The input format and transition table remain unchanged. Output uses
only the number of times D read zero before C read zero.
-/

@[expose] public section

namespace UTMs.Binary14.Fixed

open State Watch Result StateTransition

variable {r : State} (h : r = C ∨ r = L ∨ r = M)
include h in
theorem tally_output (k : ℕ) :
    (tally (variant r).step (Binary.input L (input k))).map Observe.fromD =
      (eval (variant r).step (Binary.input L (input k))).map (fun c => gap c.tape) := by
  have he := Observe.tally_output h source (load (bits k))
  rw [load_word, number_bits] at he
  exact he

include h in
theorem final_measures {xs : List Bool} {t : ℕ} {d : Binary.Config Q}
    (hr : runFor source.step t (load xs) = some d) (hs : source.step d = none) :
    let k := Binary.number xs
    Observe.Measured r (input k) (finalGap k t (answer d))
      (Observe.totalD 101 (Observe.packetSteps (k+2) t (answer d))) := by
  have hm := Observe.unpadded h hr hs
  rw [load_word, row_size, scale] at hm
  exact hm

include h in
theorem with_counter (out : ℕ → ℕ) (k : ℕ) :
    (tally (variant r).step (Binary.input L (input k))).map (out ∘ Observe.fromD) =
      (eval (variant r).step (Binary.input L (input k))).map (fun c => out (gap c.tape)) := by
  rw [← Part.map_map, tally_output h, Part.map_map]
  rfl

include h in
theorem counter_universal {α : Type} [DecidableEq α] (T : Binary.Machine α) (c : Binary.Config α) :
    (tally (variant r).step (Binary.input L (input (index T c)))).map (decode ∘ Observe.fromD) =
      (eval T.step c).map answer :=
  (with_counter h decode _).trans (universal h T c)

/-- A primitive recursive function of the D0 count alone is sufficient
for every partial recursive program, including on divergent inputs. -/
theorem counter_interpreter :
    ∃ (count : ℕ → ℕ → ℕ) (out : ℕ → ℕ), Primrec₂ count ∧ Primrec out ∧
      ∀ s, s = C ∨ s = L ∨ s = M → ∀ i n,
        (tally (variant s).step (Binary.input L (u ++ copies (count i n) v ++ w))).map out =
          (Denumerable.ofNat Nat.Partrec.Code i).eval n := by
  obtain ⟨count, out, hc, ho, he⟩ := interpreter
  exact ⟨count, out ∘ Observe.fromD, hc, ho.comp Observe.fromD_primrec,
    fun s hs i n => (with_counter hs out _).trans (he s hs i n)⟩

end UTMs.Binary14.Fixed

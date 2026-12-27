module

public import UTMs.Binary14.Compact.Run

/-!
# A complete example that fits in 115 MiB and one byte

The source has one state. Its row is ---1LA. On input 1 it takes one
step left and halts with a zero under the head and a one immediately
to its right, spelling two in little-endian order.
-/

@[expose] public section

namespace UTMs.Binary14.Compact.Example

open State StateTransition

def source : Binary.Machine (Fin 1) where
  states := [0]
  covers := by intro q; simp [show q = 0 from Subsingleton.elim _ _]
  table _ b := if b then some ⟨true, .left, 0⟩ else none

def start := Binary.input (0 : Fin 1) [true]

theorem sizes :
    (pairs (target source).storeWord).length = 268435456 ∧
    (inputWord source start).length = 963641351 ∧
    (image source start).output.size = 120455169 := by
  rw [one_state_program_cells source rfl, input_length, ← letters_ok, exported_size]
  decide +kernel

theorem example_run :
    run source start 1 = .halts 1 129287847941 212125351937 2 := by decide +kernel

theorem two {r : State} (h : r = C ∨ r = L ∨ r = M) :
    Observe.Measured r (fileWord source start) 129287847941 212125351937 ∧
    (eval (variant r).step (Binary.input L (fileWord source start))).map
      (fun z => readGap (Result.gap z.tape)) = Part.some 2 := by
  have ht := run_correct source start h 1
  rw [example_run, Correct] at ht
  obtain ⟨_,_,_,hm,hr⟩ := ht
  obtain ⟨z,hz,hg⟩ := hm.output
  rw [Part.eq_some_iff.mpr hz]
  exact ⟨hm, congrArg Part.some ((congrArg readGap hg).trans hr)⟩

end UTMs.Binary14.Compact.Example

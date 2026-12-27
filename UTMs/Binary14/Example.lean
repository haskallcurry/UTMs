module

public import UTMs.Binary14.Input

/-!
# A short run and two examples of the compiler

The short run exercises both append operations and the undefined
instruction. The two compiler examples use the simulation theorem and
do not expand the very large encoded tapes.
-/

@[expose] public section

namespace UTMs.Binary14.Example

def commands := [1, 1, 0, 0, 0, 0].flatMap cmds

/-- An explicit zero at the end agrees with the blank background. -/
def sample : List Bool :=
  [1,0,1,0,1,1,1,0,1,0,1,0,1,0,1,1,0,1,1,0,1,0].map (· == 1)

theorem sample_eq : sample = word (Grill13.encode 3 commands) [true] := by decide +kernel

set_option maxRecDepth 4096 in
/-- Start on the leftmost 1 in L. After 429 defined transitions the
head is in C on a zero. The next step is undefined. -/
theorem sample_steps :
    (runFor step 429 (Binary.input .L sample)).isSome ∧
    runFor step 430 (Binary.input .L sample) = none := by decide +kernel

/-- Scan right to the next zero. -/
def seek : Binary.Machine Unit where
  states := [()]
  covers _ := by simp
  table _ b := if b then some ⟨true, .right, ()⟩ else none

theorem seek_halts : Halts step (Binary.input .L (inputWord seek (Binary.input () [true]))) := by
  apply (universal_input _ _).mpr
  exact halts_iff.mpr ⟨⟨(), [true], false, []⟩, .single rfl, rfl⟩

/-- Move left forever, preserving every scanned bit. -/
def walk : Binary.Machine Unit where
  states := [()]
  covers _ := by simp
  table _ b := some ⟨b, .left, ()⟩

theorem walk_diverges (w : List Bool) :
    ¬Halts step (Binary.input .L (inputWord walk (Binary.input () w))) := by
  rw [universal_input, halts_iff]
  rintro ⟨_, _, h⟩
  cases h

end UTMs.Binary14.Example

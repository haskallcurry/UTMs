module

public import UTMs.Binary14.Poly.Effective

/-!
# Size of the decision compiler

The alphabet is linear in the number of source states. The cyclic
program is larger than in the numerical compiler. For a fixed source
the data are now linear in the number of explicitly stored cells.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List

def labels (n : ℕ) := 2+35040*n

def exponent (n : ℕ) :=
  let r := Nat.clog 2 ((labels n + 7)/8)
  8 + r + Nat.clog 2 (2*(3+r)+11)

def length (n m : ℕ) :=
  (512 + 624*(m+capacity m+1))*2^exponent n + 5

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

theorem label_count : (target M).rules.size = labels M.states.length := by
  have hc : (machine M).states.length = 10*M.states.length := by
    exact Counter.uniform_length (m := 10) (fun _ => by simp [stages]) M.states
  have hv : (machine M).values.length = 22 := rfl
  change 2 + 146*(machine M).gate.letters.length = _
  have he : (machine M).gate.letters.length = 24*(machine M).states.length := by
    rw [Parity.Controller.gate]
    apply Counter.uniform_length
    intro s
    simp [hv]
  rw [he,hc,labels]; omega

theorem scale : (target M).rules.scale = exponent M.states.length := by
  simp only [Compact.Rules.scale,Compact.Rules.exp,Compact.Rules.k,Compact.Rules.rank,
    label_count,exponent]

theorem period_eq : period M = 256*2^exponent M.states.length := by
  rw [period,Compact.Rules.depth,scale,Nat.pow_add]

theorem length_eq (c : Binary.Config Q) :
    (inputWord M c).length = length M.states.length (size c) := by
  rw [input_size,period_eq,length,← scale,← Compact.Rules.scale_eq,Compact.Rules.cells]
  grind

theorem one_state (h : M.states.length = 1) : period M = 2^35 := by
  rw [period_eq,h]; decide +kernel

theorem small_input : length 1 0 = 236223201285 := by decide +kernel

end UTMs.Binary14.Poly

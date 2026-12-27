module

public import UTMs.FourFive.Complete

/-!
# An example visiting all twenty state and symbol pairs

The nonblank input 434132222 encodes the runs 1, 0, 0 on four open
cells. The initial head is on the blank to its immediate left.
-/

@[expose] public section

namespace UTMs.FourFive.Example

open State Sym List

def sample := [high true, high false, high true, low false, high false,
  low true, low true, low true, low true]

theorem encoding :
    start sample = rest 2 [true,false,true,true] 0 false (replicate 4 true) := by
  decide +kernel

def visit (q : State) (x : Sym) : ℕ :=
  let n := match q with
    | A => [0,10,6,7,23]
    | B => [83,16,80,2,3]
    | C => [426,4,19,13,1]
    | D => [22,37,20,5,38]
  let i := match x with
    | blank => 0
    | low b => 1+b.toNat
    | high b => 3+b.toNat
  n[i]?.getD 0

set_option maxRecDepth 8192 in
theorem visits (q : State) (x : Sym) :
    (runFor step (visit q x) (start sample)).map (fun c => (c.state,c.tape.read)) =
      some (q,x) := by
  cases q <;> cases x <;> first | decide +kernel | cases ‹Bool› <;> decide +kernel

def finalState : Config :=
  ⟨C, blank :: (replicate 11 (high false) ++ [low true,low false,low false,blank]), blank, []⟩

set_option maxRecDepth 8192 in
theorem exact_time :
    runFor step 426 (start sample) = some finalState ∧
      step finalState = none ∧ measure finalState.tape = 11 := by
  decide +kernel

end UTMs.FourFive.Example

module

public import UTMs.Binary13.Complete

/-!
# Two finite checks of the physical table

The first word is a short test visiting all twenty-six entries.
The second is a cyclic queue program. It appends to both nonempty
and empty data before trying to delete from an empty queue.
-/

@[expose] public section

namespace UTMs.Binary13.Example

open State List

def bits (s : String) := s.toList.map (· == '1')

def sample := bits "1000011110001"

def visit (q : State) (x : Bool) : ℕ :=
  let v : ℕ × ℕ := match q with
    | A => (9,12)
    | B => (10,41)
    | D => (24,23)
    | F => (3,22)
    | I => (17,11)
    | J => (48,25)
    | L => (1,0)
    | M => (2,18)
    | P => (68,49)
    | U => (8,4)
    | V => (5,36)
    | W => (65,37)
    | X => (62,38)
  if x then v.2 else v.1

set_option maxRecDepth 8192 in
theorem visits (q : State) (x : Bool) :
    (runFor step (visit q x) (start sample)).map (fun c => (c.state,c.tape.read)) =
      some (q,x) := by
  cases q <;> cases x <;> decide +kernel

def finalState : Config := ⟨P,(bits "01010010111010111111010").reverse,false,[]⟩

set_option maxRecDepth 8192 in
theorem exact_time :
    runFor step 68 (start sample) = some finalState ∧ step finalState = none := by
  decide +kernel

def cyclic := bits "111110101010101101101101"

theorem encoded : cyclic = Binary14.pairs (program 3 0 (bits "10111111")) ++
    false :: queue 2 (bits "1101") := by decide +kernel

set_option maxRecDepth 16384 in
theorem cyclic_time :
    (runFor step 1168 (start cyclic)).map (fun c => (c.state,c.tape.read)) = some (P,false) := by
  decide +kernel

end UTMs.Binary13.Example

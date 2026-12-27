module

public import UTMs.Binary14.Example
public import UTMs.Binary14.Variants

/-!
# One fifteen-bit example exercises all 28 entries

The same observation times work for all three variants. In particular,
C on 1 occurs after F on 0 even in the variants returning to L or M.
-/

@[expose] public section

namespace UTMs.Binary14.Example

open State

def full : List Bool := [1,1,1,0,1,0,1,1,0,1,1,0,0,1,1].map (· == 1)

theorem full_eq :
    full ++ [false] = word (Grill13.encode 2 [false, true, true, true]) [false, true, true] := by
  decide +kernel

/-- Number of defined transitions before a visit to each state and bit. -/
def visit (q : State) (b : Bool) : ℕ :=
  let (z, o) := match q with
    | A => (17, 15)
    | B => (18, 203)
    | C => (640, 67)
    | D => (23, 63)
    | F => (66, 24)
    | I => (21, 20)
    | J => (22, 19)
    | L => (1, 0)
    | M => (2, 46)
    | U => (14, 4)
    | V => (5, 7)
    | W => (62, 8)
    | X => (9, 13)
    | Y => (3, 30)
  if b then o else z

def atTime (r : State) (n : ℕ) :=
  (runFor (variant r).step n (Binary.input L full)).map fun c => (c.state, c.tape.read)

set_option maxRecDepth 8192 in
theorem visits (r : State) (hr : r = C ∨ r = L ∨ r = M) (q : State) (b : Bool) :
    atTime r (visit q b) = some (q, b) := by
  rcases hr with rfl | rfl | rfl <;> cases q <;> cases b <;> decide +kernel

theorem full_steps (r : State) (hr : r = C ∨ r = L ∨ r = M) :
    atTime r 640 = some (C, false) ∧ atTime r 641 = none := by
  have hh : atTime r 640 = some (C, false) := visits r hr C false
  refine ⟨hh, ?_⟩
  obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp hh
  have hs : (variant r).step c = none := by
    obtain ⟨q, l, b, u⟩ := c
    cases he; rfl
  rw [atTime, show 641 = 640+1 from rfl, runFor_add, hc, Option.bind_some, runFor, hs]
  rfl

end UTMs.Binary14.Example

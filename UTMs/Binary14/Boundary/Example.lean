module

public import UTMs.Binary14.Boundary.Polynomial
public import UTMs.Binary14.Routes.Example

/-!
# The same fifteen bits visit every entry of all twenty-four tables

All tables execute eleven D0 transitions and have a measured length
of ten. The new halt times range from 664 to 906 head moves.
-/

@[expose] public section

namespace UTMs.Binary14.Boundary.Example

open State Watch
open Binary14.Example (full)

def time : Choice → ℕ
  | .inl r => Route.Example.time r
  | .inr e => 640 + delay (some e) 11 4

def summary (p : Choice) :=
  (runFor (logged (select p).step) (time p) (Binary.input L full,0)).map fun z =>
    (z.1.state,z.1.tape.read,read (mode p) z.1.tape,z.2)

set_option maxRecDepth 8192 in
theorem output (p : Choice) :
    summary p = some (C,stopBit (mode p),10,11) := by
  cases p with
  | inl r => cases r <;> rename_i s <;> cases s <;> decide +kernel
  | inr e =>
    cases e with
    | past x => cases x <;> decide +kernel
    | tip t b => cases t <;> cases b <;> decide +kernel

theorem exact_time (p : Choice) : Finishes (select p) full (time p) := by
  obtain ⟨⟨z,i⟩,hz,he⟩ := Option.map_eq_some_iff.mp (output p)
  refine ⟨z,erase_log hz,(instruction _ _).mpr ?_⟩
  exact ⟨congrArg Prod.fst he,congrArg (fun x => x.2.1) he⟩

/-- Witnesses for visits, listed in state order and then symbol order. -/
def times : Edge → List ℕ
  | .tip .lv b => [21,19,22,263,4,906,27,75,78,28,25,24,26,23,1,0,2,
      if b then 29 else 50,18,6,5,11,74,12,13,17,3,34]
  | .tip .rv0 b => [19,17,20,213,4,664,25,67,70,26,23,22,24,21,1,0,2,
      if b then 27 else 48,16,6,5,9,66,10,11,15,3,32]
  | .tip .rv1 b => [19,17,20,253,4,884,25,71,74,26,23,22,24,21,1,0,2,
      if b then 27 else 48,16,6,5,9,70,10,11,15,3,32]
  | .tip .rx0 b => [19,17,20,213,4,664,25,67,70,26,23,22,24,21,1,0,2,
      if b then 27 else 48,16,6,7,9,66,10,11,5,3,32]
  | .tip .rx1 b => [19,17,20,253,4,884,25,71,74,26,23,22,24,21,1,0,2,
      if b then 27 else 48,16,6,7,9,70,10,11,5,3,32]
  | .past true => [23,21,24,237,715,10,29,79,3,5,27,26,28,25,1,0,2,40,20,12,69,13,78,14,15,11,9,4]
  | .past false => [23,21,24,237,715,10,29,79,3,5,27,26,28,25,1,0,2,40,20,12,11,13,78,14,15,19,9,4]

def visit (p : Choice) (q : State) (b : Bool) :=
  match p with
  | .inl r => Route.Example.visit r q b
  | .inr e => (times e)[2*machine.states.idxOf q + b.toNat]?.getD 0

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem visits (p : Choice) (q : State) (b : Bool) :
    (runFor (select p).step (visit p q b) (Binary.input L full)).map
      (fun z => (z.state,z.tape.read)) = some (q,b) := by
  cases p with
  | inl r => exact Route.Example.visits _ _ _
  | inr e =>
    cases e with
    | past x => cases x <;> cases q <;> cases b <;> decide +kernel
    | tip t r => cases t <;> cases r <;> cases q <;> cases b <;> decide +kernel

end UTMs.Binary14.Boundary.Example

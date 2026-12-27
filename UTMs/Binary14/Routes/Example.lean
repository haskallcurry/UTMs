module

public import UTMs.Binary14.Routes.Search
public import UTMs.Binary14.Routes.Timing
public import UTMs.Binary14.Coverage

/-!
# Four halt times on the same fifteen bits

Run the actual table. On every route the head stops in C on a zero
with a run of ten ones starting two cells to its left. On the two
LF routes that run extends one cell farther to meet the head.
-/

@[expose] public section

namespace UTMs.Binary14.Route.Example

open State
open Binary14.Example (full)

def time (p : Route) := 640 + p.delay 12 2 1

def summary (p : Route) :=
  (runFor p.tm.step (time p) (Binary.input L full)).map fun z =>
    (z.state,z.tape.read,Result.gap z.tape,adjacent z.tape)

set_option maxRecDepth 8192 in
theorem output (p : Route) :
    summary p = some (C,false,10,if p.mark then 11 else 0) := by
  cases p <;> rename_i r <;> cases r <;> decide +kernel

theorem exact_time (p : Route) : p.Finishes (Binary.input L full) (640 + p.delay 12 2 1) := by
  obtain ⟨z,hz,he⟩ := Option.map_eq_some_iff.mp (output p)
  refine ⟨z,hz,(halt _ _).mpr ?_⟩
  exact ⟨congrArg Prod.fst he,congrArg (fun x => x.2.1) he⟩

/-- Account for earlier returns at the 28 visit times of the
original table. The visit to C1 is inside the first F01 return. -/
def visit (p : Route) (q : State) (b : Bool) :=
  let n := Binary14.Example.visit q b
  n + if n ≤ 24 then 0 else if n = 30 then p.delay 1 0 0
    else if n ≤ 67 then p.delay 3 0 0 else if n = 203 then p.delay 5 1 0
    else p.delay 12 2 1

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem visits (p : Route) (q : State) (b : Bool) :
    (runFor p.tm.step (visit p q b) (Binary.input L full)).map
      (fun z => (z.state,z.tape.read)) = some (q,b) := by
  cases p <;> rename_i r <;> cases r <;> cases q <;> cases b <;> decide +kernel

end UTMs.Binary14.Route.Example

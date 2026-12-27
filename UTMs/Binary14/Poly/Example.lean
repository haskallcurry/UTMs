module

public import UTMs.Binary14.Poly.Fast
public import UTMs.Binary14.Compact.Example
public import UTMs.Binary14.Coverage

/-!
# Comparing the two clocks

The one-step source has numerical output 2. Its final scanned bit
is zero. A larger example simulates the fourteen-state machine on
the fifteen-bit input that visits all its instructions.
-/

@[expose] public section

namespace UTMs.Binary14.Poly.Example

open Compact.Example (source)
open Binary14.Example (full)

def small : Report := ⟨287,6024899592195,9876948385793,false,none⟩

theorem by_source : run source Compact.Example.start 1 = .halts 1 small := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem by_packets : packets source Compact.Example.start 287 false = some small := by
  decide +kernel

def selfInput := Binary.input State.L full

def result : Report := ⟨459498145,76967650834186764291,126305888467878412289,false,none⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem self_run : run Binary14.machine selfInput 640 = .halts 640 result := by decide +kernel

theorem accurate_of_run {Q : Type} [DecidableEq Q] {M : Binary.Machine Q}
    {c : Binary.Config Q} {fuel t : ℕ} {r : Report} (h : run M c fuel = .halts t r) :
    Accurate M c r := by
  have he := run_correct M c fuel
  rw [h,Correct] at he
  exact he.2.2

theorem self_correct : Accurate Binary14.machine selfInput result :=
  accurate_of_run self_run

end UTMs.Binary14.Poly.Example

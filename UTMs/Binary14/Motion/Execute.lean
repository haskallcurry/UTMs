module

public import UTMs.Binary14.Motion.Initial
public import UTMs.Binary14.Motion.Signals
public import UTMs.Binary14.Motion.Batch
public import UTMs.Binary14.Motion.Runs
public import UTMs.Binary14.Compact.Run

/-!
# Counting physical transitions from a completed source run

The arguments t and y are the source time and answer. The queue here
is the one from the compact compiler. No data from the uncompressed
computation is needed for the calculation.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open Compact (target phase letters bias packetSteps state)
open Result (initial initial_ready initial_short answer)
open State

variable {Q : Type} [DecidableEq Q] (T : Binary.Machine Q) (c : Binary.Config Q)

theorem delay_stable : Stable (target T) (.delay 0) := by
  intro q y hy
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  rfl

def profile (k : ℕ) :=
  let U := target T
  let f := writeStats U (Columns.build U)
  batch U f (.delay 0) k (phase c.tape.read) (Phrase.start c) Stats.nil

theorem profile_ok {k : ℕ}
    (h : runFor (target T).tick k (state c.tape.read (initial c)) = some ⟨3,[]⟩) :
    profile T c k = printed (target T) k (state c.tape.read (initial c)) := by
  rw [state,← Phrase.start_ok] at h ⊢
  have he : Columns.build (target T) = cache (target T) := Columns.build_ok _ _
  dsimp only [profile]
  rw [he,batch_ok (delay_stable T) (writeStats_ok _) h,Stats.nil_app]

/-- Number of individual one-cell head movements up to the C0 halt. -/
def moves (t y : ℕ) :=
  let U := target T
  let s := letters c
  let q := phase c.tape.read
  let n := U.cells*(4*s)+q*(2*U.unitSize)
  let z := zerosPerPacket U*(4*s)+q*U.unitSize
  duration (2^U.depth) (bias (2^U.scale) s) n z (profile T c (packetSteps s t y))

variable {T c} {d : Binary.Config Q} {t : ℕ}

theorem moves_correct (hr : runFor T.step t c = some d) (hd : T.step d = none) :
    ∃ z, Moves (moves T c t (answer d)) (Binary.input L (Compact.inputWord T c)) z ∧ step z = none := by
  obtain ⟨k,hk,he,_⟩ := Compact.packet_count (initial_ready c) hr hd
  have hh := exact_steps (Compact.phase_lt c.tape.read) hk
    (bias (2^(target T).scale) (initial c).length)
  dsimp only at hh
  rw [zeros_ok,cells_ok,zeros,cells,← profile_ok T c hk] at hh
  have hl : (state c.tape.read (initial c)).data.length = 4*(initial c).length :=
    Compact.short_length (initial_short c)
  rw [hl] at hh
  dsimp only [moves,packetSteps]
  rw [Compact.letters_ok,← he,Nat.add_sub_cancel]
  exact hh

end UTMs.Binary14.Motion

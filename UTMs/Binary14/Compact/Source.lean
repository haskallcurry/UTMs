module

public import UTMs.Binary14.Compact.Finish
public import UTMs.Binary14.Compact.Input
public import UTMs.Trace

/-!
# The cost of the source computation

The source proof is shared with the eighteen-position compiler. The
five passes here take 27 packet steps per letter. At a halt they are
followed by 24 steps per child and the numerical answer.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open Result (Entry Entries Ready Generates mark answer size_bound)
open StateTransition

variable {Q : Type}

def state (p : Bool) (es : Entries Q) : Counter.Cfg (Atom (Binary.Letter Q)) :=
  ⟨phase p,row es⟩

variable [DecidableEq Q] (M : Binary.Machine Q)

def target := rules (Binary.grammar M) mark

theorem generates : Generates M (target M).tick state 27 :=
  generation (Binary.grammar M) mark

theorem step_row {c d : Binary.Config Q} {es : Entries Q} (hs : Ready c es)
    (h : M.step c = some d) :
    ∃ ys, Ready d ys ∧ ys.length = 8*es.length ∧
      runFor (target M).tick (189*es.length) (state c.tape.read es) =
        some (state d.tape.read ys) :=
  (generates M).step hs h

theorem stop_row {c : Binary.Config Q} {es : Entries Q} (hs : Ready c es)
    (hh : M.step c = none) :
    runFor (target M).tick (75*es.length + answer c) (state c.tape.read es) =
      some ⟨3,[]⟩ :=
  (generates M).finish (terminate (Binary.grammar M) mark) hs (Option.map_eq_none_iff.mp hh)

theorem packet_simulation :
    Simulates M.step (target M).tick
      (fun c y => ∃ es, Ready c es ∧ y = state c.tape.read es) where
  step := by
    rintro c _ d ⟨es, hs, rfl⟩ h
    obtain ⟨ys, hs', _, hr⟩ := step_row M hs h
    have := size_bound hs
    exact ⟨_, ⟨_, hs', rfl⟩, Result.positive_run (by omega) hr⟩
  stop := by
    rintro c _ ⟨es, hs, rfl⟩ h
    exact halts_of_reaches (reaches_of_runFor (stop_row M hs h)) (halts_now rfl)

/-- Source states are related to actual physical configurations.
Each source step costs a positive number of physical transitions. -/
theorem simulates :
    Simulates M.step machine.step
      (fun c y => ∃ p, (∃ es, Ready c es ∧ p = state c.tape.read es) ∧
        (target M).Represents p y) :=
  (packet_simulation M).trans (target M).simulates

variable {M} {c d : Binary.Config Q} {es : Entries Q} {t : ℕ}

theorem packet_count (hs : Ready c es) (hr : runFor M.step t c = some d) (hh : M.step d = none) :
    ∃ k, runFor (target M).tick k (state c.tape.read es) = some ⟨3,[]⟩ ∧
      k + 27*es.length = 102*(es.length*8^t) + answer d ∧ answer d < 2*(es.length*8^t) := by
  induction t generalizing es c with
  | zero =>
    cases hr
    refine ⟨_, stop_row M hs hh, ?_⟩
    have := size_bound hs
    have := Bool.toNat_le d.tape.read
    rw [Nat.pow_zero, Nat.mul_one, answer, Binary.number]
    omega
  | succ t ih =>
    rw [runFor] at hr
    obtain ⟨u, hcu, hu⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨ys, hy, hl, h₁⟩ := step_row M hs hcu
    obtain ⟨k, h₂, hk, ha⟩ := ih hy hu
    refine ⟨189*es.length + k, ?_, ?_⟩
    · rw [runFor_add, h₁, Option.bind_some, h₂]
    · rw [hl, Nat.mul_assoc 8] at hk ha
      rw [Nat.pow_succ, ← Nat.mul_assoc es.length]
      omega

theorem measure (hs : Ready c es) (hr : runFor M.step t c = some d) (hh : M.step d = none)
    (g : ℕ) :
    ∃ k y, y ∈ eval machine.step (Binary.input .L
      ((target M).input g (state c.tape.read es))) ∧
      Result.gap y.tape = g + (4*k+3)*39*2^(target M).scale + 3 ∧
      k + 27*es.length = 102*(es.length*8^t) + answer d ∧ answer d < 2*(es.length*8^t) := by
  obtain ⟨k, hk, hcost⟩ := packet_count hs hr hh
  have ht := (target M).timed g (state c.tape.read es) (phase_lt _)
  obtain ⟨s', hs', he⟩ := ht.advance_many hk
  obtain ⟨y, hy, hg⟩ := hs'.finish
  rw [Rules.left_start, reaches_eval he]
  refine ⟨k, y, hy, ?_, hcost⟩
  rw [hg, Rules.cells, Rules.unitSize, ← Rules.scale_eq, Nat.add_mul, Nat.add_mul,
    Nat.mul_assoc (4*k) 39, Nat.mul_assoc 4 k, Nat.mul_left_comm k 312,
    Nat.mul_left_comm k 39, Nat.mul_left_comm k 2]
  omega

end UTMs.Binary14.Compact

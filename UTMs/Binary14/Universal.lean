module

public import UTMs.Binary.Broadcast
public import UTMs.Binary14.Stop
public import UTMs.Binary14.CounterCompiler

/-!
# Universality of the fourteen-state binary machine

The source can have an arbitrary finite state set, a partial transition
table and a finite initial tape on both sides of the head. Three Genera Tag
generations simulate one step. The queue of packets implements those
generations, and the fixed binary machine implements the packet table.
-/

@[expose] public section

namespace UTMs.Binary14

open List StateTransition

namespace Compiler

open Binary Binary.Letter Expansion

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

abbrev Packet (Q : Type) := Item (Letter Q)

def target := Expansion.table (grammar M)

def Represents (p : Bool) (xs : List (Letter Q)) (c : Counter.Cfg (Packet Q)) : Prop :=
  ∃ ys us, clean ys = xs ∧ Row 18 ys us ∧ c = ⟨phase p, us⟩

omit [DecidableEq Q] in
private theorem no_stop_of_clean {ys xs : List (Letter Q)} (he : clean ys = xs)
    (hx : stop ∉ xs) : stop ∉ ys := by
  intro h
  exact hx (he ▸ mem_filter.mpr ⟨h, rfl⟩)

theorem generation {p q : Bool} {xs zs : List (Letter Q)} {u : Counter.Cfg (Packet Q)}
    (h : Produces M p xs zs q) (hu : Represents p xs u) (hn : xs ≠ []) (hx : stop ∉ xs) :
    ∃ v, Represents q zs v ∧ Reaches₁ (target M).tick u v := by
  obtain ⟨ys, us, he, hr, rfl⟩ := hu
  have he' : clean (Genera.next (grammar M) p ys) = zs := by rw [next_clean, he, h.out]
  have hq : Genera.advance (grammar M) p ys = q := by rw [advance_clean, he, h.phase]
  have hne : ys ≠ [] := by intro h; subst ys; exact hn he.symm
  obtain ⟨vs, hv, ht⟩ := hr.generation (G := grammar M) p hne (no_stop_of_clean he hx)
  rw [hq] at ht
  exact ⟨_, ⟨_, _, he', hv, rfl⟩, ht⟩

theorem terminate {p : Bool} {u : Counter.Cfg (Packet Q)} (hu : Represents p [stop] u) :
    Halts (target M).tick u := by
  obtain ⟨ys, us, he, hr, rfl⟩ := hu
  apply hr.stop (G := grammar M)
  change count stop ys = 1
  rw [← count_filter (p := real) (by rfl)]
  change count stop (clean _) = 1
  rw [he, count_cons_self, count_nil]

def Matches (c : Binary.Config Q) (g : Counter.Cfg (Packet Q)) : Prop :=
  if M.fetch c = none then Halts (target M).tick g else Represents false (initial c) g

theorem simulate : Simulates M.step (target M).tick (Matches M) where
  step := by
    intro c g c' hr hstep
    have hc : M.fetch c ≠ none := by
      intro h
      rw [Binary.Machine.step, h] at hstep
      cases hstep
    rw [Matches, ite_eq_right hc] at hr
    obtain ⟨g₁, hr₁, h₁⟩ := generation M (first_generation M hstep) hr
      (initial_ne_nil c) (initial_no_stop c)
    by_cases h : M.fetch c' = none
    · obtain ⟨g₂, hr₂, h₂⟩ := generation M (second_stop M c' h) hr₁
        (middle_ne_nil c') (middle_no_stop c')
      exact ⟨g₂, by rw [Matches, ite_eq_left h]; exact terminate M hr₂, h₁.trans h₂⟩
    · obtain ⟨g₂, hr₂, h₂⟩ := generation M (second_generation M c' h) hr₁
        (middle_ne_nil c') (middle_no_stop c')
      obtain ⟨g₃, hr₃, h₃⟩ := generation M (third_generation M c') hr₂
        (finalWord_ne_nil c') (finalWord_no_stop c')
      exact ⟨g₃, by rwa [Matches, ite_eq_right h], h₁.trans (h₂.trans h₃)⟩
  stop := by
    intro c g hr h
    have hc : M.fetch c = none := Option.map_eq_none_iff.mp h
    rwa [Matches, ite_eq_left hc] at hr

def packets (c : Binary.Config Q) : List (Packet Q) :=
  if M.fetch c = none then [] else (initial c).flatMap fun x => block x 18

theorem packets_match (c : Binary.Config Q) :
    Matches M c ⟨0, packets M c⟩ := by
  unfold Matches packets
  split
  · exact halts_now rfl
  · exact ⟨_, _, initial_clean c, Row.start 18 (initial c), rfl⟩

end Compiler

open Compiler

variable {Q : Type} [DecidableEq Q]

/-- Compile the source machine and configuration to the fixed table.
The program on the left depends on the source machine alone. -/
def compile (M : Binary.Machine Q) (c : Binary.Config Q) : Config :=
  (target M).input (packets M c)

/-- The relation at source step boundaries, through the packet and word queues. -/
def Represents (M : Binary.Machine Q) : Binary.Config Q → Config → Prop :=
  Relation.Comp (Matches M)
    (Relation.Comp (target M).Represents (Words.Represents (target M).costExp))

/-- Each source step takes a finite positive number of transitions of the fixed table. -/
theorem simulates (M : Binary.Machine Q) : Simulates M.step machine.step (Represents M) :=
  (simulate M).trans ((target M).simulate.trans (Words.simulate _))

theorem compile_represents (M : Binary.Machine Q) (c : Binary.Config Q) :
    Represents M c (compile M c) := by
  let T := target M
  refine ⟨_, packets_match M c, ⟨T.program, (packets M c).flatMap T.packet⟩,
    ?_, T.program_cost, 0, 0, rfl⟩
  refine ⟨by change 0 < 18; decide, _, [], T.packed_input _, ?_, ?_⟩ <;> simp [T]

/-- The halting equivalence is unbounded, in both directions. -/
theorem universal (M : Binary.Machine Q) (c : Binary.Config Q) :
    Halts machine.step (compile M c) ↔ Halts M.step c :=
  (simulates M).halts_iff (compile_represents M c)

end UTMs.Binary14

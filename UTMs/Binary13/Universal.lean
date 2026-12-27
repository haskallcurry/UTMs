module

public import UTMs.Binary13.Stack

/-!
# A thirteen-state two-symbol universal Turing machine

Each continuing binary source step has a positive simulation.
A halted source orders the finite queue to drain. The initial head
scans the first bit of the program on an otherwise blank tape.
-/

@[expose] public section

namespace UTMs.Binary13

open List StateTransition
open Binary14

namespace Stack

open Binary14.Solo

variable {Q : Type} {M : Binary.Machine Q} (D : Hardware M)
  {c : Binary.Config Q} {us : Memory} {a : Binary.Action Q}

def records (M : Binary.Machine Q) (c : Binary.Config Q) (us : Memory) :=
  us.map (init (Poly.direction M c.state c.tape.read))

theorem one (hu : Stores c us) (ha : M.fetch c = some a) :
    let d := Binary.execute c.tape a
    ∃ vs, Stores d vs ∧ Modulo.Sends D (control c) (records M c us)
      (control d) (records M d vs) := by
  change M.table c.state c.tape.read = some a at ha
  have hr := ready a.move us (depth us.length) hu.base (base_upper _)
  have he : (values us).length = us.length := length_map _
  have hr' : Ready a.move (values us) (base (values us).length) (depth us.length)
      (us.map (init a.move)) := by rw [he]; exact hr
  obtain ⟨ys,hy,h₁⟩ := Stack.loop D ha hr' (by rw [he]; exact hu.pos)
  obtain ⟨hv,_,hb⟩ := update_stores hu hy
  have h₂ := Stack.pop D ha _ hy.bit
  have hd : Poly.direction M c.state c.tape.read = a.move := by rw [Poly.direction,ha]; rfl
  rw [← hb] at h₂
  refine ⟨_,hv,?_⟩
  rw [records,hd]
  exact h₁.trans h₂

def Encoded (c : Binary.Config Q) (z : Config) :=
  ∃ us, Stores c us ∧ Modulo.Represents D (control c) (records M c us) z

theorem simulates : Simulates M.step step (Encoded D) where
  step := by
    rintro c z d ⟨us,hu,hz⟩ hc
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨vs,hv,ht⟩ := one D hu ha
    obtain ⟨w,hw,hr⟩ := ht.run hz
    exact ⟨w,⟨vs,hv,hw⟩,hr⟩
  stop := by
    rintro c z ⟨us,hu,hz⟩ hc
    have hh : M.table c.state c.tape.read = none := Option.map_eq_none_iff.mp hc
    have ho : (Solo.machine M).stop (control c) ≠ none := by simp [Solo.machine,Solo.stop,Solo.control,hh]
    exact (Modulo.done D ho _).stop hz

def word (c : Binary.Config Q) :=
  Modulo.word D (control c) (records M c (load c))

theorem halts (c : Binary.Config Q) :
    Halts step (start (word D c)) ↔ Halts M.step c := by
  obtain ⟨z,hz,h⟩ := Modulo.load D (control c) (records M c (load c))
  have hr : Reaches step (start (word D c)) z := .single h
  exact (show Halts step (start (word D c)) ↔ Halts step z by unfold Halts; rw [reaches_eval hr]).trans
    ((simulates D).halts_iff ⟨_,load_stores c,hz⟩)

theorem exists_hardware (M : Binary.Machine Q) : Nonempty (Hardware M) := by
  classical
  let : Fintype (Control Q) := Fintype.ofList (Solo.machine M).states (Solo.machine M).covers
  let : Fintype Item := Fintype.ofList (Solo.machine M).values (Solo.machine M).contains
  exact realizable (Modulo.convert (Solo.machine M)).plan.rule

end Stack

variable {Q : Type} (M : Binary.Machine Q)

/-- One choice of layout per source machine, independent of the source tape. -/
noncomputable def hardware := Classical.choice (Stack.exists_hardware M)

noncomputable def word (c : Binary.Config Q) := Stack.word (hardware M) c

theorem simulates : Simulates M.step step (Stack.Encoded (hardware M)) :=
  Stack.simulates _

theorem universal (c : Binary.Config Q) :
    Halts step (start (word M c)) ↔ Halts M.step c := Stack.halts _ _

end UTMs.Binary13

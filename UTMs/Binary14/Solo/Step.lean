module

public import UTMs.Binary14.Solo.Loop

/-!
# One source step

The new state and scanned bit are broadcast in the last scan. Its
header inserts the just-written bit on the opposite side. Spent
records take no part in either stack but still contribute to the clock.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List Parity
open Poly (Value stack direction other towards)

variable {Q : Type}

structure Stores (c : Binary.Config Q) (us : Memory) : Prop where
  data : Poly.Stores c (values us)
  pos : 0 < us.length
  base : marks Prod.snd us = Solo.base us.length

def control (c : Binary.Config Q) : Control Q := ⟨c.state,c.tape.read,.pick⟩

def config (M : Binary.Machine Q) (c : Binary.Config Q) (us : Memory) :=
  Controller.start (control c) (us.map (init (direction M c.state c.tape.read)))

theorem config_length (M : Binary.Machine Q) (c : Binary.Config Q) (us : Memory) :
    (config M c us).data.length = 4+us.length := by
  rw [config,Controller.start_size,length_map]

def amount (n a : ℕ) := cost (depth n) n a (n-base n) + charge n 0

variable {c c' : Binary.Config Q} {us : Memory} {a : Binary.Action Q} {ys : List Item}

theorem update_stores (hu : Stores c us) (hy : Selected a.move (values us) ys) :
    Stores (Binary.execute c.tape a) (store a ys) ∧
    (store a ys).length = us.length+1 ∧
    (Binary.execute c.tape a).tape.read = (stack a.move (values us)).headD false := by
  have hl : (store a ys).length = us.length+1 := by
    rw [store,length_cons,length_map,hy.length,values,length_map]
  have hb : marks Prod.snd (store a ys) = base (store a ys).length := by
    rw [stored_base,hy.base,values,length_map,hl]
  refine ⟨⟨?_,by omega,hb⟩,hl,?_⟩
  · rw [stored_values]
    have ht := hy.tail
    have ho := hy.other
    rcases a with ⟨x,d,q⟩
    cases d <;> simp only [other] at ht ho <;>
      simp [Poly.Stores,Binary.execute,Tape.move,Tape.atLeft,Tape.atRight,
        Poly.stack_cons,other,Value.readAt,ht,ho,hu.data.1,hu.data.2]
  · rcases a with ⟨x,d,q⟩
    cases d <;> simp [Binary.execute,Tape.move,Tape.atLeft,Tape.atRight,hu.data.1,hu.data.2]

variable [DecidableEq Q] (M : Binary.Machine Q)

theorem one (hu : Stores c us) (ha : M.fetch c = some a) :
    let d := Binary.execute c.tape a
    ∃ vs, Stores d vs ∧ vs.length = us.length+1 ∧
      runFor (table M).tick (amount us.length (towards a.move c)) (config M c us) =
        some (config M d vs) := by
  change M.table c.state c.tape.read = some a at ha
  have hr := ready a.move us (depth us.length) hu.base (base_upper _)
  have he : (values us).length = us.length := length_map _
  have hn := hu.pos
  have hr' : Ready a.move (values us) (base (values us).length) (depth us.length)
      (us.map (init a.move)) := by rw [he]; exact hr
  obtain ⟨ys,hy,h₁⟩ := loop ha hr' (by omega)
  obtain ⟨hv,hl,hb⟩ := update_stores hu hy
  have h₂ := popping M _ _ ys ha _ hy.bit
  have hd : direction M c.state c.tape.read = a.move := by rw [direction,ha]; rfl
  have hx : marks Item.extra (us.map (init a.move)) = us.length-base us.length := by
    have := initial_extra a.move us
    rw [hu.base] at this
    omega
  rw [he,initial_pick,hx,← Poly.towards_stack hu.data] at h₁
  rw [hy.length,he,← hb] at h₂
  refine ⟨_,hv,hl,?_⟩
  rw [config,config,hd]
  exact h₁.trans h₂

theorem finish (c : Binary.Config Q) (us : Memory) (hc : M.step c = none) :
    runFor (table M).tick (cleanup us.length c.tape.read) (config M c us) = some ⟨3,[]⟩ := by
  have hh : M.table c.state c.tape.read = none := Option.map_eq_none_iff.mp hc
  have hs : (machine M).stop (control c) = some c.tape.read := by simp [machine,stop,control,hh]
  simpa only [length_map] using! (machine M).halt hs (us.map (init (direction M c.state c.tape.read)))

end UTMs.Binary14.Solo

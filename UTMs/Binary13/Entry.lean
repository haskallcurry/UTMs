module

public import UTMs.Binary13.Modulo
public import UTMs.Binary13.Build

/-!
# From a logical scan to actual tape configurations

The initial head scans the first one of the finite input. One
left move establishes the program-turn convention. The relation
retains a valid queue, all the spare counts, and the unread suffix.
-/

@[expose] public section

namespace UTMs.Binary13

open List StateTransition
open Binary14 (pairs packed_ne_nil)

def start (w : List Bool) := Binary.input State.L w

def Period.input (P : Period) (w : List Bool) :=
  pairs (program P.d 0 (code P.groups)) ++ false :: queue 2 w

theorem Period.enter (P : Period) (w : List Bool) :
    step (start (P.input w)) = some (P.ready 0 0 w) := by
  have hn := packed_ne_nil (d := P.d) (w := code P.groups) ((code_length _).trans P.power)
  have he : program P.d 0 (code P.groups) ≠ [] := hn
  obtain ⟨b,bs,h⟩ := exists_cons_of_ne_nil he
  rw [input,ready,atTurn,h]
  rfl

namespace Modulo

variable {α σ : Type} {C : Binary14.Solo.Controller σ α} (D : Hardware C)

abbrev Item (α : Type) := Controller.Item (α × Bool)

def payload (xs : List α) : List (Item α) :=
  Controller.data (xs.map zero) (Controller.clock D.r)

def state (s : σ) : Controller.State (σ × Option Bool) (α × Bool) :=
  .run (s,none)

def row (s : σ) (h : ℕ) (vs : Plan.Storage (Item α)) :=
  D.write (Plan.layout D.r h (state s) [] vs)

def word (s : σ) (xs : List α) :=
  D.period.input (token true ++ row D s 0 ((payload D xs).map (fun x => (x,0))))

def Represents (s : σ) (xs : List α) (z : Config) :=
  ∃ h vs, Plan.values vs = payload D xs ∧ ∃ a, Lag 0 a ∧ Good (a ++ row D s h vs) ∧
    ∃ n g, z = D.period.ready n g (a ++ row D s h vs)

theorem load (s : σ) (xs : List α) :
    ∃ z, Represents D s xs z ∧ step (start (word D s xs)) = some z := by
  let vs := (payload D xs).map fun x => (x,0)
  refine ⟨_,⟨0,vs,?_,token true,⟨rfl,rfl⟩,Device.good D _,0,0,rfl⟩,Period.enter _ _⟩
  unfold Plan.values vs
  rw [map_map]
  exact map_id _

variable {D} {s t : σ} {xs ys : List α} {z : Config}

theorem Sends.run (h : Sends D s xs t ys) (hz : Represents D s xs z) :
    ∃ w, Represents D t ys w ∧ Reaches₁ step z w := by
  obtain ⟨k,vs,hv,a,ha,hw,n,g,rfl⟩ := hz
  obtain ⟨l,ws,he,ht⟩ := h k vs hv
  rw [Plan.Travel,D.zero] at ht
  obtain ⟨b,hb,hb'⟩ := ht a ha
  obtain ⟨hg,n',g',hu⟩ := hb' n g hw
  exact ⟨_,⟨l,ws,he,b,hb,hg,n',g',rfl⟩,hu⟩

theorem Ends.stop (h : Ends D s xs) (hz : Represents D s xs z) : Halts step z := by
  obtain ⟨k,vs,hv,a,ha,hw,n,g,rfl⟩ := hz
  exact h k vs hv a ha n g hw

end Modulo

end UTMs.Binary13

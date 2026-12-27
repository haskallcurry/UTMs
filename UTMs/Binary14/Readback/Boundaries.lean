module

public import UTMs.Binary14.Readback.Frame

/-!
# Adaptive observation times

One decoded row gives the number of packet periods to the next row.
If the source halts, the predicted observation is later than the final
event. No separate transition-table test is needed.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List

variable {Q : Type} (M : Binary.Machine Q) {c d : Binary.Config Q}
  {w : List Value} {p : Bool} {k : ℕ}

theorem jump_large (c : Binary.Config Q) (n : ℕ) (p : Bool) :
    30*(n+capacity n+1) < jump M c n p := by
  have := Bool.toNat_le (carry n)
  rw [jump]
  dsimp only [distance,amount]
  rw [Nat.add_mul (3*depth n) 3]
  omega

theorem jump_step (h : M.step c = some d) (n : ℕ) (p : Bool) :
    jump M c n p = 2*p.toNat + increment M n c d - 2*(carry n).toNat := by
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp h
  change M.table c.state c.tape.read = some a at ha
  subst d
  rw [jump,increment,direction,ha]
  rcases a with ⟨x,l,q⟩
  cases l <;> rfl

variable [DecidableEq Q]

theorem counted_one (hw : Stores c w) (hc : M.step c = some d) (p : Bool) :
    ∃ v, Stores d v ∧ v.length = w.length+1 ∧
      runFor (target M).rules.tick (jump M c w.length p) (config M c w p) =
        some (config M d v (carry w.length)) := by
  obtain ⟨v,hv,hl,n,_,_,_,hc',hr⟩ := one M hw hc p
  refine ⟨v,hv,hl,?_⟩
  rw [jump_step M hc,← hc',Nat.add_sub_cancel,hr]

theorem counted_end (hc : M.step c = none) (w : List Value) (p : Bool) :
    runFor (target M).rules.tick (jump M c w.length p) (config M c w p) = none := by
  have hh : M.table c.state c.tape.read = none := Option.map_eq_none_iff.mp hc
  have hs : (machine M).stop (control c) = some c.tape.read := by
    simp [machine,stop,control,hh]
  obtain ⟨k,hk,_,_,hr⟩ := (machine M).halt _ (memory M c w) hs p
  rw [memory_size] at hk
  have hl := hk.trans_lt (jump_large M c w.length p)
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hl
  change jump M c w.length p = k+1+j at hj
  rw [hj,runFor_add,runFor_add,config,target,hr,Option.bind_some,runFor]; rfl

abbrev Point (Q : Type) := ℕ × Frame Q

def sample (r : Route) (word : List Bool) (k : ℕ) : Part (Point Q) :=
  ((target M).rules.measure r word k).bind fun u =>
    Part.ofOption ((decode u.data).map (fun h => (k,h)))

def observe (r : Route) (word : List Bool) : ℕ → Part (Point Q)
  | 0 => sample M r word 0
  | i+1 => (observe r word i).bind fun z => sample M r word (z.1+z.2.2)

variable (r : Route) (a : Binary.Config Q)

theorem sample_eq (hw : Stores c w)
    (h : runFor (target M).rules.tick k (initial M a) = some (config M c w p)) :
    sample M r (inputWord M a) k = Part.some (k,c,jump M c w.length p) := by
  have hq : (initial M a).pos < 4 := Nat.zero_lt_succ _
  rw [sample,inputWord,Compact.Rules.measure_ok r hq h,Part.bind_some,read_config M hw]
  rfl

theorem sample_none (h : runFor (target M).rules.tick k (initial M a) = none) :
    sample M r (inputWord M a) k = Part.none := by
  have hq : (initial M a).pos < 4 := Nat.zero_lt_succ _
  rw [sample,inputWord,Compact.Rules.measure_none r hq h,Part.bind_none]

end UTMs.Binary14.Poly

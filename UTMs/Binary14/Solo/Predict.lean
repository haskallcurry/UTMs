module

public import UTMs.Binary14.Solo.Universal
public import UTMs.Binary14.Reduce.Run

/-!
# Predicting the number of packet operations

The source runner uses just the two stack lengths, the number of
records and the accumulated cost. The lengths are updated in constant
time. The recursion in the cost formula has logarithmic depth.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List StateTransition
open Poly (Widths widths)
open Reduce.Decision (bit decode)

variable {Q : Type} (M : Binary.Machine Q)

def follow : ℕ → Binary.Config Q → Widths → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0,c,_,n,t,k => if (M.fetch c).isSome then none else some (t,k+cleanup n c.tape.read)
  | fuel+1,c,u,n,t,k =>
    match M.fetch c with
    | none => some (t,k+cleanup n c.tape.read)
    | some a => follow fuel (Binary.execute c.tape a) (u.move a.move) (n+1) (t+1)
        (k+amount n (u.get a.move))

def clock (c : Binary.Config Q) (fuel : ℕ) :=
  follow M fuel c (widths c) (records (Poly.size c)) 0 0

def predict (c : Binary.Config Q) (scale fuel : ℕ) :=
  match clock M c fuel with
  | none => Result.Verdict.running
  | some (t,k) =>
    let g := Poly.finalGap scale k
    Result.Verdict.halts t g (Compact.totalD scale k) (decode g)

variable [DecidableEq Q] (c : Binary.Config Q)

def run := predict M c (rules M).scale

def Correct (fuel : ℕ) : Option (ℕ × ℕ) → Prop
  | none => ∃ d, runFor M.step (fuel+1) c = some d
  | some (t,k) => t ≤ fuel ∧ (∃ d, runFor M.step t c = some d ∧ M.step d = none) ∧
      runFor (table M).tick k (initial M c) = some ⟨3,[]⟩

theorem follow_correct (fuel : ℕ) {d : Binary.Config Q} {us : Memory} {t k : ℕ}
    (hu : Stores d us) (hd : runFor M.step t c = some d)
    (hk : runFor (table M).tick k (initial M c) = some (config M d us)) :
    Correct M c (t+fuel) (follow M fuel d (widths d) us.length t k) := by
  induction fuel generalizing t k d us with
  | zero =>
    rw [follow]
    cases ha : M.fetch d with
    | none =>
      have hs : M.step d = none := by rw [Binary.Machine.step,ha]; rfl
      refine ⟨le_rfl,⟨d,hd,hs⟩,?_⟩
      rw [runFor_add,hk,Option.bind_some,finish M _ _ hs]
    | some a =>
      refine ⟨Binary.execute d.tape a,?_⟩
      rw [Nat.add_zero,runFor_add,hd,Option.bind_some,runFor,Binary.Machine.step,ha]
      rfl
  | succ fuel ih =>
    rw [follow]
    cases ha : M.fetch d with
    | none =>
      have hs : M.step d = none := by rw [Binary.Machine.step,ha]; rfl
      refine ⟨Nat.le_add_right _ _,⟨d,hd,hs⟩,?_⟩
      rw [runFor_add,hk,Option.bind_some,finish M _ _ hs]
    | some a =>
      obtain ⟨vs,hv,hl,hr⟩ := one M hu ha
      have ht : runFor M.step (t+1) c = some (Binary.execute d.tape a) := by
        rw [runFor_add,hd,Option.bind_some,runFor,Binary.Machine.step,ha]; rfl
      have hp : runFor (table M).tick (k+amount us.length (Poly.towards a.move d)) (initial M c) =
          some (config M (Binary.execute d.tape a) vs) := by
        rw [runFor_add,hk,Option.bind_some,hr]
      have h := ih hv ht hp
      rw [hl,← Poly.widths_move,← Poly.widths_get,show t+1+fuel = t+(fuel+1) by omega] at h
      exact h

theorem clock_correct (fuel : ℕ) : Correct M c fuel (clock M c fuel) := by
  have h := follow_correct M c fuel (k := 0) (t := 0) (load_stores c) rfl rfl
  rw [load_size,Nat.zero_add] at h
  exact h

theorem run_correct (r : Route) (fuel : ℕ) :
    Reduce.Correct M c r (fileWord M c) bit decode fuel (run M c fuel) := by
  have h := clock_correct M c fuel
  unfold run predict
  cases hc : clock M c fuel with
  | none =>
    rw [hc,Correct] at h
    exact h
  | some z =>
    obtain ⟨t,k⟩ := z
    rw [hc,Correct] at h
    obtain ⟨hl,⟨d,hd,hs⟩,hr⟩ := h
    have hm := measures M c r (padding M c) hr
    refine ⟨hl,⟨d,hd,hs,?_⟩,hm,rfl⟩
    have he := (file_universal M c r).1
    have hu := congrArg (Part.map Poly.read) hm.1
    rw [Part.map_map,Part.map_some] at hu
    have hv : d ∈ eval M.step c := mem_eval.mpr ⟨reaches_of_runFor hd,hs⟩
    rw [Part.eq_some_iff.mpr hv,Part.map_some] at he
    exact congrArg Bool.toNat (Part.some_injective (he.symm.trans hu))

end UTMs.Binary14.Solo

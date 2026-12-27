module

public import UTMs.Binary14.Poly.Step
public import UTMs.Binary14.Compact.Input
public import UTMs.Trace

/-!
# Simulating an arbitrary source run

After t moves the record list has exactly its initial length plus t.
Each simulated move uses an even number of packet operations. The
stopping phase preserves the final scanned bit as a parity test.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List StateTransition

instance {α : Type} : Nonempty (Parity.Slot α) := ⟨.drain false⟩

theorem budget_mono {m n : ℕ} (h : m ≤ n) : budget m ≤ budget n :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (depth_mono h)) _) (Nat.add_le_add_right
      (Nat.add_le_add h (capacity_mono h)) _))

def bound (m t : ℕ) := (t+1) * budget (m+t)

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)
  {c d : Binary.Config Q} {w : List Value} {t : ℕ}

def cleanup (n : ℕ) (d : Bool) :=
  28*(n+capacity n+1) + 2*((capacity n+1)/2) + d.toNat - 3

theorem finish (w : List Value) (b : Bool) (hc : M.step c = none) :
    ∃ k, k ≤ budget w.length ∧ (k%2 = 0 ↔ c.tape.read = true) ∧
      k = 2*b.toNat + cleanup w.length c.tape.read ∧
      runFor (target M).rules.tick k (config M c w b) = some ⟨3,[]⟩ := by
  have hh : M.table c.state c.tape.read = none := Option.map_eq_none_iff.mp hc
  have hs : (machine M).stop (control c) = some c.tape.read := by
    simp [machine,stop,control,hh]
  obtain ⟨k,hk,hb,he,hr⟩ := (machine M).halt _ (memory M c w) hs b
  rw [memory_size] at hk
  refine ⟨k,?_,hb,?_,hr⟩
  · rw [budget,Nat.add_mul]
    omega
  · rw [memory,beginRow,control,charge,triggers] at he
    simp [ticks,Parity.marks] at he
    rw [cleanup,capacity]
    have := Nat.two_pow_pos (depth w.length)
    omega

theorem many (hw : Stores c w) (b : Bool) (hr : runFor M.step t c = some d) :
    ∃ v, Stores d v ∧ v.length = w.length+t ∧ ∃ k p, k ≤ t*budget (w.length+t) ∧ k%2 = 0 ∧
      runFor (target M).rules.tick k (config M c w b) = some (config M d v p) := by
  induction t generalizing w c b with
  | zero => cases hr; exact ⟨w,hw,rfl,0,b,Nat.zero_le _,rfl,rfl⟩
  | succ t ih =>
    rw [runFor] at hr
    obtain ⟨e,he,ht⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨u,hu,hl,n,_,hn,hpar,_,hs⟩ := one M hw he b
    obtain ⟨v,hv,hvl,k,p,hk,hbit,hh⟩ := ih hu (carry w.length) ht
    have le : u.length + t = w.length + (t+1) := by omega
    rw [le] at hk
    refine ⟨v,hv,hvl.trans le,n+k,p,?_,by omega,?_⟩
    · have h := budget_mono (Nat.le_add_right w.length (t+1))
      rw [Nat.succ_mul]
      omega
    · rw [runFor_add,hs,Option.bind_some,hh]

def initial (c : Binary.Config Q) := config M c (load c) false

theorem complete (hr : runFor M.step t c = some d) (hd : M.step d = none) :
    ∃ k, k ≤ bound (size c) t ∧ (k%2 = 0 ↔ d.tape.read = true) ∧
      runFor (target M).rules.tick k (initial M c) = some ⟨3,[]⟩ := by
  obtain ⟨v,_,hl,k,p,hk,hbit,hm⟩ := many M (load_stores c) false hr
  obtain ⟨n,hn,he,_,hs⟩ := finish M v p hd
  rw [hl,load_size] at hn
  rw [load_size] at hk
  refine ⟨k+n,?_,by rw [Nat.add_mod,hbit,Nat.zero_add,Nat.mod_mod]; exact he,?_⟩
  · rw [bound,Nat.succ_mul]; omega
  · rw [initial,runFor_add,hm,Option.bind_some,hs]

def Encoded (c : Binary.Config Q) (y : Counter.Cfg (Parity.Slot (Parity.Letter (Control Q) Cell))) :=
  ∃ w p, Stores c w ∧ y = config M c w p

theorem packet_simulation : Simulates M.step (target M).rules.tick (Encoded M) where
  step := by
    rintro c _ d ⟨w,b,hw,rfl⟩ h
    obtain ⟨v,hv,_,k,hk,_,_,_,hr⟩ := one M hw h b
    exact ⟨_,⟨v,carry w.length,hv,rfl⟩,Result.positive_run hk hr⟩
  stop := by
    rintro c _ ⟨w,b,_,rfl⟩ hc
    obtain ⟨_,_,_,_,hr⟩ := finish M w b hc
    exact halts_of_reaches (reaches_of_runFor hr) (halts_now rfl)

theorem simulates : Simulates M.step Binary14.machine.step
    (fun c y => ∃ a, Encoded M c a ∧ (target M).rules.Represents a y) :=
  (packet_simulation M).trans (target M).rules.simulates

end UTMs.Binary14.Poly

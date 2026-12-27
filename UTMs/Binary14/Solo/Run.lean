module

public import UTMs.Binary14.Solo.Cost
public import UTMs.Binary14.Poly.Run

/-!
# Whole computations and divergence

The initial row uses a spent record only for two empty stacks.
The number of records increases by exactly one per source move.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List StateTransition
open Poly (Value)

def seed (w : List Value) := if w.isEmpty then [Value.spent] else w

def mark (w : List Value) : Memory :=
  let h := base w.length
  ((w.take h).map fun x => (x,true)) ++ ((w.drop h).map fun x => (x,false))

theorem mark_values (w : List Value) : values (mark w) = w := by
  simp [values,mark,Function.comp_def]

theorem mark_length (w : List Value) : (mark w).length = w.length := by
  rw [← length_map (f := Prod.fst),← values,mark_values]

theorem mark_base (w : List Value) (hw : 0 < w.length) :
    Parity.marks Prod.snd (mark w) = base (mark w).length := by
  rw [mark_length]
  simp [Parity.marks,mark,Function.comp_def,map_const',count_replicate,min_eq_left (base_lower hw)]

variable {Q : Type}

def load (c : Binary.Config Q) := mark (seed (Poly.load c))

def records (m : ℕ) := max 1 m

theorem load_size (c : Binary.Config Q) : (load c).length = records (Poly.size c) := by
  rw [load,mark_length,← Poly.load_size]
  cases Poly.load c with
  | nil => rfl
  | cons x xs => simp [seed,records]

theorem load_stores (c : Binary.Config Q) : Stores c (load c) := by
  have hn : 0 < (load c).length := by rw [load_size,records]; omega
  refine ⟨?_,hn,mark_base _ (by rwa [load,mark_length] at hn)⟩
  rw [load,mark_values]
  have hw := Poly.load_stores c
  cases h : Poly.load c with
  | nil => rw [h] at hw; exact hw
  | cons x xs => rw [h] at hw; exact hw

variable [DecidableEq Q] (M : Binary.Machine Q) {c d : Binary.Config Q} {us : Memory} {t : ℕ}

def initial (c : Binary.Config Q) := config M c (load c)

omit [DecidableEq Q] in
theorem initial_size (c : Binary.Config Q) :
    (initial M c).data.length = 4+records (Poly.size c) := by
  rw [initial,config_length,load_size]

theorem many (hu : Stores c us) (hr : runFor M.step t c = some d) :
    ∃ vs, Stores d vs ∧ vs.length = us.length+t ∧ ∃ k, k ≤ t*budget (us.length+t) ∧ k%2 = 0 ∧
      runFor (table M).tick k (config M c us) = some (config M d vs) := by
  induction t generalizing us c with
  | zero => cases hr; exact ⟨us,hu,rfl,0,Nat.zero_le _,rfl,rfl⟩
  | succ t ih =>
    rw [runFor] at hr
    obtain ⟨e,he,ht⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨a,ha,ha'⟩ := Option.map_eq_some_iff.mp he
    subst e
    obtain ⟨v,hv,hl,hk⟩ := one M hu ha
    obtain ⟨vs,hvs,hlv,k,hk',hp,hh⟩ := ih hv ht
    have le : v.length+t = us.length+(t+1) := by omega
    rw [le] at hk'
    have hm := amount_bounds hu.pos (towards_le hu a.move)
    refine ⟨vs,hvs,hlv.trans le,amount us.length (Poly.towards a.move c)+k,?_,by omega,?_⟩
    · have h := budget_mono (Nat.le_add_right us.length (t+1))
      rw [Nat.succ_mul]; omega
    · rw [runFor_add,hk,Option.bind_some,hh]

def bound (m t : ℕ) := (t+1)*budget (records m+t)

theorem complete (hr : runFor M.step t c = some d) (hd : M.step d = none) :
    ∃ k, k ≤ bound (Poly.size c) t ∧ (k%2 = 0 ↔ d.tape.read = true) ∧
      runFor (table M).tick k (initial M c) = some ⟨3,[]⟩ := by
  obtain ⟨vs,_,hl,k,hk,hb,hm⟩ := many M (load_stores c) hr
  rw [load_size] at hl hk
  have he := cleanup_le vs.length d.tape.read
  rw [hl] at he
  refine ⟨k+cleanup vs.length d.tape.read,?_,?_,?_⟩
  · rw [hl,bound,Nat.succ_mul]; omega
  · rw [Nat.add_mod,hb,Nat.zero_add,Nat.mod_mod,cleanup_bit]
  · rw [initial,runFor_add,hm,Option.bind_some,finish M _ _ hd]

def Encoded (c : Binary.Config Q) (y : Counter.Cfg (Token Q)) :=
  ∃ us, Stores c us ∧ y = config M c us

theorem packet_simulation : Simulates M.step (table M).tick (Encoded M) where
  step := by
    rintro c _ d ⟨us,hu,rfl⟩ h
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨vs,hv,_,hk⟩ := one M hu ha
    exact ⟨_,⟨vs,hv,rfl⟩,Result.positive_run (amount_bounds hu.pos (towards_le hu a.move)).1 hk⟩
  stop := by
    rintro c _ ⟨us,_,rfl⟩ hc
    exact halts_of_reaches (reaches_of_runFor (finish M c us hc)) (halts_now rfl)

end UTMs.Binary14.Solo

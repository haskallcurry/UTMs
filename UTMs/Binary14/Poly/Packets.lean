module

public import UTMs.Binary14.Poly.Size
public import UTMs.Binary14.Poly.Queue

/-!
# Running the decision compiler's packet queue

No source step bound is needed. A packet limit supplies the fuel.
A completed run gives the exact gap, event count, final source bit
and optionally the number of moves on the original table.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List StateTransition Motion Watch

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

theorem outside (j : ℕ) (h : (target M).rules.size ≤ j) :
    (target M).rules.label j = none := by
  change 2+146*(target M).letters.length ≤ j at h
  change (target M).label j = none
  rw [Parity.Gate.label,ite_eq_right (by omega),getElem?_eq_none (by omega)]
  rfl

theorem build_ok : Columns.build (target M).rules = cache (target M).rules := by
  unfold Columns.build cache
  apply map_congr_left
  intro i _
  rw [area_count,Columns.population_ok _ _ (outside M)]

def weights (timed : Bool) :=
  let T := (target M).rules
  let areas := if timed then Columns.build T else []
  fun x => if timed then writeStats T areas x else Stats.nil

theorem weights_ok (timed : Bool) (h : timed = true) :
    ∀ x, weights M timed x = Stats.ofBits (Compact.physical ((target M).rules.raw x)) := by
  intro x
  simp only [weights,h,↓reduceIte,build_ok]
  exact writeStats_ok _ _

structure Report where
  packets : ℕ
  gap : ℕ
  events : ℕ
  bit : Bool
  moves : Option ℕ
  deriving Repr, DecidableEq

variable (c : Binary.Config Q)

def motion (a : Stats) :=
  let T := (target M).rules
  duration (period M) 0 (Motion.cells T (initial M c)) (zeros T (initial M c)) a

def report (k : ℕ) (moves : Option ℕ) : Report :=
  let s := (target M).rules.scale
  let g := finalGap s k
  ⟨k,g,Compact.totalD s k,read g,moves⟩

def packets (fuel : ℕ) (timed : Bool) : Option Report :=
  let s := initial M c
  let q : Queue _ := ⟨s.pos,s.data,[]⟩
  let T := (target M).rules
  let areas := if timed then Columns.build T else []
  let score x := if timed then writeStats T areas x else Stats.nil
  let r := Queue.loop T score fuel 0 q Stats.nil
  r.map fun v => report M v.1 (if timed then some (motion M c v.2) else none)

def Accurate (r : Report) :=
  runFor (target M).rules.tick r.packets (initial M c) = some ⟨3,[]⟩ ∧
  (∀ p : Route,
    (eval p.tm.step (start M c)).map (fun z => Result.gap z.tape) = Part.some r.gap ∧
    tally p.tm.step (start M c) = Part.some r.events) ∧
  read r.gap = r.bit ∧ readD r.events = r.bit ∧
  (eval M.step c).map (fun d => d.tape.read) = Part.some r.bit ∧
  ∀ n ∈ r.moves, Route.base.Finishes (start M c) n

theorem accurate {k : ℕ} (h : runFor (target M).rules.tick k (initial M c) = some ⟨3,[]⟩)
    (m : Option ℕ) (hm : ∀ n ∈ m, Route.base.Finishes (start M c) n) :
    Accurate M c (report M k m) := by
  refine ⟨h,fun p => measures M c p h,rfl,?_,?_,hm⟩
  · simp only [report,read_events,read_gap]
  · have he := (measures M c Route.base h).2
    rw [← (universal M c Route.base).2,he,Part.map_some]
    simp only [report,read_events,read_gap]

theorem final_pos {k q : ℕ}
    (h : runFor (target M).rules.tick k (initial M c) = some ⟨q,[]⟩) : q = 3 := by
  have he : (⟨q,[]⟩ : Counter.Cfg _) ∈ eval (target M).rules.tick (initial M c) :=
    mem_eval.mpr ⟨reaches_of_runFor h,rfl⟩
  have hh : Halts M.step c :=
    ((packet_simulation M).halts_iff (b := initial M c) ⟨_,_,load_stores c,rfl⟩).mp he.choose
  obtain ⟨d,hd,hs⟩ := UTMs.halts_iff.mp hh
  obtain ⟨t,ht⟩ := runFor_of_reaches hd
  obtain ⟨_,_,_,hk⟩ := complete M ht hs
  have he' : (⟨3,[]⟩ : Counter.Cfg _) ∈ eval (target M).rules.tick (initial M c) :=
    mem_eval.mpr ⟨reaches_of_runFor hk,rfl⟩
  exact congrArg Counter.Cfg.pos (Part.mem_unique he he')

theorem motion_ok {k : ℕ}
    (h : runFor (target M).rules.tick k (initial M c) = some ⟨3,[]⟩) :
    Route.base.Finishes (start M c) (motion M c (printed (target M).rules k (initial M c))) := by
  have hh := Motion.exact_steps (show (initial M c).pos < 4 from Nat.zero_lt_succ _) h 0
  dsimp only at hh
  rw [Motion.zeros_ok,Motion.cells_ok] at hh
  rw [Route.Finishes,Route.base,Route.original]
  exact hh

def PacketResult (fuel : ℕ) (timed : Bool) : Option Report → Prop
  | none => ∃ u, runFor (target M).rules.tick (fuel+1) (initial M c) = some u
  | some r => r.packets ≤ fuel ∧ r.moves.isSome = timed ∧ Accurate M c r

theorem packets_correct (fuel : ℕ) (timed : Bool) :
    PacketResult M c fuel timed (packets M c fuel timed) := by
  let s := initial M c
  let q : Queue _ := ⟨s.pos,s.data,[]⟩
  have he := Queue.loop_ok (target M).rules (weights M timed) timed (weights_ok M timed)
    fuel 0 q Stats.nil
  have hq : q.flat = initial M c := by simp [Queue.flat,q,s]
  change PacketResult M c fuel timed
    ((Queue.loop (target M).rules (weights M timed) fuel 0 q Stats.nil).map
      fun v => report M v.1 (if timed then some (motion M c v.2) else none))
  generalize Queue.loop _ _ fuel 0 q Stats.nil = z at he ⊢
  cases z with
  | none =>
    rw [Queue.Correct,hq] at he
    exact he
  | some v =>
    rcases v with ⟨k,a⟩
    rw [Queue.Correct,hq] at he
    obtain ⟨j,hj,b,hk,hr,ha⟩ := he
    rw [Nat.zero_add] at hk
    subst k
    have := final_pos M c hr
    subst b
    refine ⟨hj,?_,accurate M c hr _ ?_⟩
    · cases timed <;> rfl
    · intro n hn
      split at hn
      · rename_i ht
        rw [ha ht,Stats.nil_app] at hn
        cases hn
        exact motion_ok M c hr
      · cases hn

end UTMs.Binary14.Poly

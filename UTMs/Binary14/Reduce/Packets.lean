module

public import UTMs.Binary14.Reduce.Cache

/-!
# Measured execution of a reduced program

Run one operation of the smaller finite table at a time. A finished
report gives measurements of the physical machine on the byte-aligned
file. This runner does not step the source machine.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce

open List Motion
open Poly (Queue)
open Compact (Rules Frame)

structure Report where
  packets : ℕ
  gap : ℕ
  events : ℕ
  output : ℕ
  moves : Option ℕ
  deriving Repr, DecidableEq

namespace Plan

variable {α : Type} (p : Plan α) (T : Rules α) (c : Counter.Cfg α) (g : ℕ)
    (read : ℕ → ℕ)

def motion (a : Stats) :=
  let S := p.rules T
  let v := p.convert T c
  duration (2^S.depth) g (Motion.cells S v) (zeros S v) a

def summarize (s k : ℕ) (moves : Option ℕ) : Report :=
  let gap := g+(4*k+3)*39*2^s+3
  ⟨k,gap,Compact.totalD s k,read gap,moves⟩

def runOn (s : ℕ) (score : p.Label → Stats) (time : Stats → ℕ)
    (fuel : ℕ) (timed : Bool) : Option Report :=
  let v := p.convert T c
  let q : Queue _ := ⟨v.pos,v.data,[]⟩
  let result := Queue.loop (Cache.table (p.rules T)) score fuel 0 q Stats.nil
  result.map fun x => summarize g read s x.1 (if timed then some (time x.2) else none)

def packets (fuel : ℕ) (timed : Bool) : Option Report :=
  p.runOn T c g read (p.rules T).scale (p.score (p.scores T timed)) (p.motion T c g) fuel timed

def Ends := ∀ {k q}, runFor T.tick k c = some ⟨q,[]⟩ → q = 3

def Accurate (w : List Bool) (fuel : ℕ) (timed : Bool) : Option Report → Prop
  | none => ∃ u, runFor T.tick (fuel+1) c = some u
  | some a => a.packets ≤ fuel ∧ runFor T.tick a.packets c = some ⟨3,[]⟩ ∧
      (∀ r : Route, Observed r w a.gap a.events) ∧ read a.gap = a.output ∧
      a.moves.isSome = timed ∧ ∀ n ∈ a.moves, Route.base.Finishes (Binary.input .L w) n

variable {p T c} {roots : List α} (h : p.Valid T roots) (hc : p.Active T c)

include h hc in
theorem Valid.runOn_ok (P : Frame (p.rules T)) {w : List Bool}
    (hw : Compact.Padding.More (Binary.input .L (P.input g (p.convert T c))) (Binary.input .L w))
    (hs : Ends T c) (fuel : ℕ) (timed : Bool) {score : p.Label → Stats} {time : Stats → ℕ}
    (hscores : timed = true → ∀ x, score x = Stats.ofBits (Compact.physical (P.raw x)))
    (htime : ∀ a, time a = duration (2^P.depth) g (P.payload (p.convert T c)).length
      ((P.payload (p.convert T c)).count false) a) :
    Accurate T c read w fuel timed (p.runOn T c g read P.scale score time fuel timed) := by
  let v := p.convert T c
  let q : Queue _ := ⟨v.pos,v.data,[]⟩
  have he := Queue.works (p.rules T) score P timed hscores
    fuel 0 q Stats.nil
  have hq : q.flat = p.convert T c := by simp [Queue.flat,q,v]
  simp only [runOn,Cache.table_eq]
  generalize Queue.loop _ _ fuel 0 q Stats.nil = z at he ⊢
  cases z with
  | none =>
    rw [Queue.Works,hq] at he
    obtain ⟨_,hu⟩ := he
    obtain ⟨d,hd,_⟩ := h.lift hc hu
    exact ⟨d,hd⟩
  | some v =>
    rcases v with ⟨k,a⟩
    rw [Queue.Works,hq] at he
    obtain ⟨j,hj,b,hk,hr,ha⟩ := he
    rw [Nat.zero_add] at hk
    subst k
    have hu := h.lift_end hc hr
    have := hs hu
    subst b
    refine ⟨hj,hu,fun r => h.measures_frame g hc P r hu hw,rfl,?_,?_⟩
    · cases timed <;> rfl
    · intro n hn
      change n ∈ (if timed then some (time a) else none) at hn
      split at hn
      · rename_i ht
        rw [ha ht,Stats.nil_app] at hn
        cases hn
        rw [htime]
        have hr' := Timing.exact_steps P (show v.pos < 4 from hc.1) hr g
        have hh := (Motion.variant_stops (.inl rfl) (w := P.input g v) hr').padding hw
        rw [Motion.Stops,variant_C] at hh
        rw [Route.Finishes,Route.base,Route.original]
        exact hh
      · cases hn

variable {w : List Bool}
    (hw : Compact.Padding.More (Binary.input .L (p.word T c g)) (Binary.input .L w))

include h hc hw in
theorem Valid.packets_correct (hs : Ends T c) (fuel : ℕ) (timed : Bool) :
    Accurate T c read w fuel timed (p.packets T c g read fuel timed) := by
  refine h.runOn_ok g read hc (p.rules T).frame hw hs fuel timed (p.score_ok T timed) ?_
  intro a
  change _ = duration (2^(p.rules T).depth) g ((p.rules T).payload (p.convert T c)).length
    (((p.rules T).payload (p.convert T c)).count false) a
  rw [Motion.zeros_ok,Motion.cells_ok]
  rfl

end Plan

end UTMs.Binary14.Reduce

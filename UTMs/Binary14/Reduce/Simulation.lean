module

public import UTMs.Binary14.Reduce.Plan

/-!
# Projection commutes with every packet operation

The control position and queue length are unchanged by projection.
Both machines make exactly the same number of packet operations.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce.Plan

open List
open Compact (Rules)

variable {α : Type} (p : Plan α) (T : Rules α)

def convert (c : Counter.Cfg α) : Counter.Cfg p.Label :=
  ⟨c.pos,c.data.map (p.project T)⟩

def Active (c : Counter.Cfg α) := c.pos < 4 ∧ p.covers T c.data

def Related (c : Counter.Cfg α) (v : Counter.Cfg p.Label) :=
  p.Active T c ∧ v = p.convert T c

variable {p T} {c d : Counter.Cfg α} {roots : List α} (h : p.Valid T roots)

include h

theorem Valid.active (hq : c.pos < 4) (hx : ∀ x ∈ c.data, x ∈ roots) : p.Active T c :=
  ⟨hq,all_eq_true.mpr (fun x ha => all_eq_true.mp h.start x (hx _ ha))⟩

theorem Valid.step (hc : p.Active T c) (hs : T.tick c = some d) :
    p.Active T d ∧ (p.rules T).tick (p.convert T c) = some (p.convert T d) := by
  rcases c with ⟨q,_|⟨x,xs⟩⟩
  · cases hs
  obtain ⟨hq,hl⟩ := hc
  change (x::xs).all (p.live T) = true at hl
  obtain ⟨hx,hxs⟩ := Bool.and_eq_true_iff.mp hl
  obtain ⟨ha,he⟩ := h.children x hx q hq
  cases hs
  constructor
  · refine ⟨Compact.advance_lt _ _,?_⟩
    exact all_append.trans (Bool.and_eq_true_iff.mpr ⟨hxs,ha⟩)
  · have hm : (p.rules T).move (p.project T x) = T.move x := h.move _ hx
    simp only [convert,map_cons,Rules.tick,hm,he,map_append]

theorem Valid.run {k : ℕ} (hc : p.Active T c) (hr : runFor T.tick k c = some d) :
    p.Active T d ∧ runFor (p.rules T).tick k (p.convert T c) = some (p.convert T d) := by
  induction k generalizing c with
  | zero => cases hr; exact ⟨hc,rfl⟩
  | succ k ih =>
    rw [runFor] at hr
    obtain ⟨u,hu,hd⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨ha,hs⟩ := h.step hc hu
    obtain ⟨hh,ht⟩ := ih ha hd
    exact ⟨hh,by rw [runFor,hs,Option.bind_some,ht]⟩

/-- The reduced queue cannot make an extra step after the original one stops. -/
theorem Valid.lift {k : ℕ} {u : Counter.Cfg p.Label} (hc : p.Active T c)
    (hu : runFor (p.rules T).tick k (p.convert T c) = some u) :
    ∃ d, runFor T.tick k c = some d ∧ p.convert T d = u := by
  induction k generalizing c with
  | zero => exact ⟨c,rfl,Option.some.inj hu⟩
  | succ k ih =>
    cases ht : T.tick c with
    | none =>
      rcases c with ⟨q,_|⟨x,xs⟩⟩
      · cases hu
      · cases ht
    | some a =>
      obtain ⟨ha,hv⟩ := h.step hc ht
      rw [runFor,hv,Option.bind_some] at hu
      obtain ⟨d,hd,he⟩ := ih ha hu
      exact ⟨d,by rw [runFor,ht,Option.bind_some,hd],he⟩

theorem Valid.lift_end {k q : ℕ} (hc : p.Active T c)
    (hu : runFor (p.rules T).tick k (p.convert T c) = some ⟨q,[]⟩) :
    runFor T.tick k c = some ⟨q,[]⟩ := by
  obtain ⟨⟨i,xs⟩,hd,he⟩ := h.lift hc hu
  simp only [convert,Counter.Cfg.mk.injEq,map_eq_nil_iff] at he
  rw [← he.1,← he.2]
  exact hd

theorem Valid.simulates : Simulates T.tick (p.rules T).tick (p.Related T) where
  step := by
    rintro c _ d ⟨hc,rfl⟩ hs
    obtain ⟨ha,hr⟩ := h.step hc hs
    exact ⟨_,⟨ha,rfl⟩,.single hr⟩
  stop := by
    rintro ⟨q,_ | ⟨x,xs⟩⟩ _ ⟨_,rfl⟩ hs
    · exact halts_now rfl
    · cases hs

theorem Valid.halts (hc : p.Active T c) :
    Halts (p.rules T).tick (p.convert T c) ↔ Halts T.tick c :=
  h.simulates.halts_iff ⟨hc,rfl⟩

end UTMs.Binary14.Reduce.Plan

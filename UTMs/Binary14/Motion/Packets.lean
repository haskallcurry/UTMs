module

public import UTMs.Binary14.Motion.Chunk
public import UTMs.Binary14.Compact.Input

/-!
# Timing the compact packet machine

A packet carrying x always writes exactly the same bits, regardless of
the irrelevant cells in its encoding. The four-position counter selects
the placement of these bits in the queue.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open List
open Compact (Rules Frame physical physical_append physical_length physical_valid)

namespace Timing

variable {α : Type} {T : Rules α} (P : Frame T)

/-- Full queue, followed by a partial packet representing the counter. -/
def Layout (c : Counter.Cfg α) (w : Bits) :=
  c.pos < 4 ∧ ∃ u v, P.Packed c.data u ∧ v.length = c.pos*P.unitSize ∧ w = u ++ v

def printed : ℕ → Counter.Cfg α → Stats
  | 0, _ => Stats.nil
  | k+1, c =>
    match c.data with
    | [] => Stats.nil
    | x :: _ => Stats.ofBits (physical (P.raw x)) ++ printed k ((T.tick c).getD c)

variable {P} {w : Bits} {c d : Counter.Cfg α}

/-- Follow any number of full program periods. -/
theorem follow {k : ℕ} (hw : Layout P c w) (hr : runFor T.tick k c = some d) (t g : ℕ) :
    let a := printed P k c
    let m := k*P.cells
    ∃ v, Layout P d v ∧
      Trip (2^P.depth) t g m a (physical w) (physical v)
        (ready P.depth t g P.program (physical w))
        (ready P.depth (t+(m+a.ones)) (g+m) P.program (physical v)) := by
  induction k generalizing w c t g with
  | zero =>
    cases hr
    simp only [printed, Nat.zero_mul, show Stats.nil.ones = 0 from rfl, Nat.add_zero]
    exact ⟨_, hw, .refl⟩
  | succ k ih =>
    rw [runFor] at hr
    obtain ⟨e,he,hk⟩ := Option.bind_eq_some_iff.mp hr
    rcases c with ⟨q,xs⟩
    obtain ⟨hq,u,y,hu,hy,rfl⟩ := hw
    change P.Packed xs u at hu
    cases hu with
    | nil => cases he
    | @cons x xs p rest hp hrest =>
      cases he
      obtain ⟨f,tail,hf,ht,ho⟩ := P.output x hq hy
      have hv : Layout P ⟨Compact.advance q (T.move x),xs ++ T.out x q⟩
          (rest ++ (y ++ P.raw x)) :=
        ⟨Compact.advance_lt _ _,_,_,hrest.append hf,ht,by rw [ho,append_assoc]⟩
      have hl : (physical p).length = P.cells := by
        rw [physical_length, hp.1, Frame.cells, Frame.period]; omega
      have h := (P.read hp).chunk
      have h₁ := chunk h [] (physical (rest ++ y)) (by rw [append_nil,P.program_length x])
        (by rw [← physical_append]; exact physical_valid _) t g
      have ha := chunk_length h
      rw [hl] at ha
      rw [append_nil,nil_append,hl,← physical_append, ← physical_append, append_assoc rest, ← ha] at h₁
      obtain ⟨v,hv',h₂⟩ := ih hv hk (t+(P.cells+(Stats.ofBits (physical (P.raw x))).ones)) (g+P.cells)
      refine ⟨v,hv',?_⟩
      have total := h₁.trans h₂
      dsimp only [printed,Rules.tick,Option.getD,Stats.app_ones]
      rw [append_assoc p, Nat.succ_mul, Nat.add_comm (k*P.cells)]
      have reorder (i j : ℕ) :
          t + (P.cells+i) + (k*P.cells+j) = t + (P.cells+k*P.cells+(i+j)) := by omega
      rw [reorder, Nat.add_assoc g] at total
      exact total

end Timing

variable {α : Type} (T : Rules α)

abbrev printed := Timing.printed T.frame
abbrev Layout := Timing.Layout T.frame

variable {T} {w : Bits} {c d : Counter.Cfg α}

theorem follow {k : ℕ} (hw : Layout T c w) (hr : runFor T.tick k c = some d) (t g : ℕ) :
    let a := printed T k c
    let m := k*T.cells
    ∃ v, Layout T d v ∧
      Trip (2^T.depth) t g m a (physical w) (physical v)
        (ready T.depth t g T.program (physical w))
        (ready T.depth (t+(m+a.ones)) (g+m) T.program (physical v)) :=
  Timing.follow hw hr t g

end UTMs.Binary14.Motion

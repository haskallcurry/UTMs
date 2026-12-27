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
open Compact (Rules physical physical_append physical_length physical_valid)

variable {α : Type} (T : Rules α)

/-- Full queue, followed by a partial packet representing the counter. -/
def Layout (c : Counter.Cfg α) (w : Bits) :=
  c.pos < 4 ∧ ∃ u v, T.Packed c.data u ∧ v.length = c.pos*T.unitSize ∧ w = u ++ v

def printed : ℕ → Counter.Cfg α → Stats
  | 0, _ => Stats.nil
  | k+1, c =>
    match c.data with
    | [] => Stats.nil
    | x :: _ => Stats.ofBits (physical (T.raw x)) ++ printed k ((T.tick c).getD c)

variable {T} {w : Bits} {c d : Counter.Cfg α}

/-- Follow any number of full program periods. -/
theorem follow {k : ℕ} (hw : Layout T c w) (hr : runFor T.tick k c = some d) (t g : ℕ) :
    let a := printed T k c
    let m := k*T.cells
    ∃ v, Layout T d v ∧
      Trip (2^T.depth) t g m a (physical w) (physical v)
        (ready T.depth t g T.program (physical w))
        (ready T.depth (t+(m+a.ones)) (g+m) T.program (physical v)) := by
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
    change T.Packed xs u at hu
    cases hu with
    | nil => cases he
    | @cons x xs p rest hp hrest =>
      cases he
      obtain ⟨f,tail,hf,ht,ho⟩ := T.output x hq hy
      have hv : Layout T ⟨Compact.advance q (T.move x),xs ++ T.out x q⟩
          (rest ++ (y ++ T.raw x)) :=
        ⟨Compact.advance_lt _ _,_,_,hrest.append hf,ht,by rw [ho,append_assoc]⟩
      have hl : (physical p).length = T.cells := by
        rw [physical_length, hp.1, Rules.cells, Rules.period]; omega
      have h := (T.read hp).chunk
      have h₁ := chunk h [] (physical (rest ++ y)) (by rw [append_nil,T.program_length x])
        (by rw [← physical_append]; exact physical_valid _) t g
      have ha := chunk_length h
      rw [hl] at ha
      rw [append_nil,nil_append,hl,← physical_append, ← physical_append, append_assoc rest, ← ha] at h₁
      obtain ⟨v,hv',h₂⟩ := ih hv hk (t+(T.cells+(Stats.ofBits (physical (T.raw x))).ones)) (g+T.cells)
      refine ⟨v,hv',?_⟩
      have total := h₁.trans h₂
      dsimp only [printed,Rules.tick,Option.getD,Stats.app_ones]
      rw [append_assoc p, Nat.succ_mul, Nat.add_comm (k*T.cells)]
      have reorder (i j : ℕ) :
          t + (T.cells+i) + (k*T.cells+j) = t + (T.cells+k*T.cells+(i+j)) := by omega
      rw [reorder, Nat.add_assoc g] at total
      exact total

end UTMs.Binary14.Motion

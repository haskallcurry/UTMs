module

public import UTMs.Binary14.Motion.Packets

/-!
# Exact head moves through the final failed deletion

The interpreter starts on the first guard 1, takes one step to the
turning point on its left, and executes the successful commands.
The last D still costs a forward scan but no return scan.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open State List
open Compact (Rules Frame physical physical_length physical_valid idle)

namespace Timing

variable {α : Type} {T : Rules α} {P : Frame T} [Nonempty α]
    {t g : ℕ} {u w : Bits} {a : Stats} {q : ℕ}

theorem residual (hw : Layout P ⟨q,[]⟩ w) (t g : ℕ) :
    ∃ p, p.length+1 = 2^P.depth ∧
      Trip (2^P.depth) t g (physical w).length Stats.nil (physical w) []
        (ready P.depth t g P.program (physical w))
        (ready P.depth (t+((physical w).length+Stats.nil.ones))
          (g+(physical w).length) (true :: p) []) := by
  obtain ⟨hq,_,v,hu,hv,he⟩ := hw
  change P.Packed [] _ at hu
  cases hu
  rw [nil_append] at he
  subst v
  change w.length = q*P.unitSize at hv
  change q < 4 at hq
  have hlt : w.length < P.before := by
    rw [hv,Frame.unitSize,← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right P.h (by omega)) P.before_gt
  obtain ⟨p,hp⟩ : ∃ p, P.program = idle w.length ++ true :: p := by
    have hh : idle P.before = idle w.length ++ true :: replicate (2*P.before-2*w.length-1) true := by
      unfold idle
      rw [← replicate_succ, replicate_append_replicate]
      exact congrArg (fun n => replicate n true) (by omega)
    rw [Frame.program, hh, append_assoc, append_assoc, cons_append]
    exact ⟨_,rfl⟩
  obtain ⟨x⟩ := ‹Nonempty α›
  have hl := P.program_length x
  rw [hp] at hl
  have hc := (Compact.skip w).chunk
  have h := chunk hc (true :: p) [] hl (by rw [append_nil]; exact physical_valid w) t g
  rw [append_nil, ← hp, ← chunk_length hc] at h
  refine ⟨p ++ idle w.length, ?_, h⟩
  rw [length_append, length_cons] at hl
  rw [length_append]; omega

end Timing

variable {t g : ℕ} {u : Bits} {a : Stats}

/-- P counts commands per period. The initial gap has g+2 ones.
The initial queue has n cells, of which z are zeros. -/
def duration (P g n z : ℕ) (a : Stats) :=
  let d := n+a.size
  1 + cost P 0 g n d a + 2*z + (2*(P+(d+a.ones))+6 + (g+d+2+2))

def Stops (r : State) (w : Bits) (time : ℕ) :=
  ∃ z, runFor (variant r).step time (Binary.input L w) = some z ∧ (variant r).step z = none

theorem settle {m : ℕ} {p : Bits} {x : Config}
    (h : Trip (2^t) 0 g m a u [] x (ready t (0+(m+a.ones)) (g+m) (true :: p) []))
    (hp : p.length+1 = 2^t) {start : Config} (hs : Moves 1 start x) :
    ∃ z, Moves (duration (2^t) g u.length (u.count false) a) start z ∧ step z = none := by
  obtain ⟨h₁,i,hi,h₂⟩ := h
  simp only [length_nil, Nat.zero_add] at h₁
  subst m
  rw [count_nil, Nat.mul_zero, Nat.add_zero] at h₂
  subst i
  obtain ⟨z,hz,he⟩ := failed hp (0+(u.length+a.size+a.ones)) (g+(u.length+a.size))
  have ht := (hs.trans hi.moves).trans hz
  rw [Nat.zero_add, ← Nat.add_assoc 1] at ht
  exact ⟨_,ht,he⟩

variable {α : Type} {T : Rules α} [Nonempty α] {q : ℕ}

namespace Timing

theorem exact_steps (P : Frame T) {k : ℕ} {c : Counter.Cfg α} (hq : c.pos < 4)
    (hr : runFor T.tick k c = some ⟨q,[]⟩) (g : ℕ) :
    let data := P.payload c
    let time := duration (2^P.depth) g data.length (data.count false) (printed P k c)
    ∃ z, Moves time (Binary.input L (P.input g c)) z ∧ step z = none := by
  let w := c.data.flatMap P.packet ++ replicate (c.pos*P.unitSize) false
  have hw : Layout P c w := ⟨hq, _, _, P.packed_input _, length_replicate, rfl⟩
  obtain ⟨v,hv,h₁⟩ := follow hw hr 0 g
  obtain ⟨p,hp,h₂⟩ := residual hv (0+(k*P.cells+(printed P k c).ones)) (g+k*P.cells)
  have ht := h₁.trans h₂
  have he (m n a b : ℕ) : 0+(m+a)+(n+b) = 0+(m+n+(a+b)) := by omega
  rw [he, Nat.add_assoc g, show Stats.nil.ones = 0 from rfl, Nat.add_zero, Stats.app_nil] at ht
  have hs : Moves 1 (Binary.input L (P.input g c))
      (ready P.depth 0 g P.program (physical w)) := by
    change Moves 1 (Binary.input L (P.input g c)) (beginAt P.storeWord (queue (g+2) (P.payload c)))
    obtain ⟨b,bs,he⟩ := exists_cons_of_ne_nil P.store_ne_nil
    rw [Frame.input, he]; rfl
  exact settle ht hp hs

end Timing

theorem exact_steps {k : ℕ} {c : Counter.Cfg α} (hq : c.pos < 4)
    (hr : runFor T.tick k c = some ⟨q,[]⟩) (g : ℕ) :
    let data := T.payload c
    let time := duration (2^T.depth) g data.length (data.count false) (printed T k c)
    ∃ z, Moves time (Binary.input L (T.input g c)) z ∧ step z = none :=
  Timing.exact_steps T.frame hq hr g

end UTMs.Binary14.Motion

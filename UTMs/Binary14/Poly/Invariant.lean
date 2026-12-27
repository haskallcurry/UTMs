module

public import UTMs.Binary14.Poly.Pick

/-!
# Two simultaneous halvings

The clock contains exactly a power of two active positions. Record
selection rounds up. The size track rounds down, so it remains full
exactly when the original memory filled the clock.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List Parity

structure Ready (d : Dir) (w : List Value) (k : ℕ) (m : List Record) (t : List Bool) : Prop where
  data : content m = w
  first : First d m
  pick : marks Record.pick m ≤ 2^k
  size : marks Record.size m ≤ 2^k
  full : marks Record.size m = 2^k ↔ w.length = t.length
  clock : marks id t = 2^k

def ticks (k : ℕ) := replicate (2^k) true

def beginRow (d : Dir) (w : List Value) (k : ℕ) := row (w.map (init d)) (ticks k)

theorem begin_length (d : Dir) (w : List Value) (k : ℕ) :
    (beginRow d w k).length = w.length + 2^k := by simp [beginRow,row_length,ticks]

theorem initial_count (d : Dir) (w : List Value) :
    marks Record.size (w.map (init d)) = w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [map_cons,marks_cons,ih]
    simp [init,Nat.add_comm]

theorem ready (d : Dir) (w : List Value) (k : ℕ) (hw : w.length ≤ 2^k) :
    Ready d w k (w.map (init d)) (ticks k) := by
  have hs := initial_count d w
  refine ⟨?_,initial_first d w,?_,?_,?_,?_⟩
  · simp [content,Function.comp_def,init]
  · have := marks_le Record.pick (w.map (init d))
    rw [length_map] at this
    exact this.trans hw
  · rwa [hs]
  · simp [hs,ticks]
  · simp [ticks,marks]

variable {d : Dir} {w : List Value} {k : ℕ} {m : List Record} {t : List Bool}

theorem Ready.length (h : Ready d w k m t) : m.length = w.length := by
  rw [← h.data,content,length_map]

theorem filtered_content (m : List Record) : content (shrink (choose m)) = content m := by
  rw [content,shrink,thin_preserve _ countOne Record.data (fun _ _ => rfl),
    choose,thin_preserve _ chooseOne Record.data (fun _ _ => rfl)]
  rfl

theorem filtered_pick (m : List Record) :
    marks Record.pick (shrink (choose m)) = (marks Record.pick m + 1)/2 := by
  rw [← choose_marks,shrink,marks,thin_preserve _ countOne Record.pick (fun _ _ => rfl)]
  rfl

theorem filtered_size (m : List Record) :
    marks Record.size (shrink (choose m)) = marks Record.size m / 2 := by
  rw [shrink_marks,choose,marks,thin_preserve _ chooseOne Record.size (fun _ _ => rfl)]
  rfl

theorem Ready.advance (h : Ready d w (k+1) m t) :
    Ready d w k (shrink (choose m)) (half t) := by
  rcases h with ⟨hd,hf,hp,hs,hb,ht⟩
  rw [Nat.pow_succ] at hp hs hb ht
  refine ⟨(filtered_content m).trans hd,hf.choose.shrink,?_,?_,?_,?_⟩
  · rw [filtered_pick]; omega
  · rw [filtered_size]; omega
  · rw [filtered_size,half_size,← hb]; omega
  · rw [half_marks,ht]; omega

theorem Ready.more (h : Ready d w (k+1) m t) : parityOf id t = false := by
  rw [parityOf,h.clock,Nat.pow_succ]
  simp

theorem Ready.last (h : Ready d w 0 m t) : parityOf id t = true := by
  rw [parityOf,h.clock]; rfl

theorem Ready.filled (h : Ready d w 0 m t) :
    parityOf Record.size m = decide (w.length = t.length) := by
  have hs := h.size
  rw [Nat.pow_zero] at hs
  rw [parityOf]
  apply decide_eq_decide.mpr
  rw [← h.full,Nat.pow_zero]; omega

theorem spend_size (m : List Record) :
    marks Record.size (m.map spend) = marks Record.size m := by
  have h (x : Record) : (spend x).size = x.size := by unfold spend; split <;> rfl
  simp [marks,Function.comp_def,h]

theorem Ready.after {Q : Type} (h : Ready d w 0 m t) (a : Binary.Action Q) :
    parityOf Record.size (pushed a :: m.map spend) = decide (w.length = t.length) := by
  rw [← h.filled,parityOf,marks_cons,spend_size]
  simp [parityOf,pushed]

end UTMs.Binary14.Poly

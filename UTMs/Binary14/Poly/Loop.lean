module

public import UTMs.Binary14.Poly.Charges

/-!
# Running the selection loop

Each round scans the clock, the candidate marks and the size marks.
The last clock scan sees a single remaining mark. The length of the
row stays constant throughout this loop.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List Parity

variable {Q : Type} [DecidableEq Q] {M : Binary.Machine Q} {q : Q} {b : Bool} {a : Binary.Action Q}
  {w : List Value} {m : List Record} {t : List Bool} {k : ℕ}

omit [DecidableEq Q] in
theorem running (ha : M.table q b = some a) :
    (machine M).stop ⟨q,b,.check⟩ = none := by simp [machine,stop,ha]

omit [DecidableEq Q] in
theorem last_signal (M : Binary.Machine Q) (q : Q) (b : Bool) (s : Stage)
    (m : List Record) (t : List Bool) :
    (scan ((machine M).signal ⟨q,b,s⟩) false (row m t)).1 =
      decide (triggers m t s % 2 = 1) := by
  rw [parity_eq,parityOf,← signal_count]
  rfl

theorem round (ha : M.table q b = some a) (h : Ready a.move w (k+1) m t) :
    (machine M).Sends ⟨q,b,.check⟩ (row m t)
      ⟨q,b,.check⟩ (row (shrink (choose m)) (half t)) (3*(w.length+t.length+1))
      (cycleCost k (w.length+t.length+1) m) (parityOf Record.size m) := by
  have hc := check_step M q b m t
  rw [h.more] at hc
  have h₁ := (machine M).single (running ha) hc
  have h₂ := (machine M).single (by rfl) (choose_step M q b m (half t))
  have h₃ := (machine M).single (by rfl) (count_step M q b (choose m) (half t))
  refine ((h₁.trans h₂).trans h₃).bound ?_ ?_ ?_
  · simp only [row_length,half_size,choose,thin_size,h.length]; omega
  · rw [charge,charge,charge,triggers,triggers,triggers,chosen_size,h.clock,Nat.pow_succ]
    simp only [half_size,choose,thin_size,h.length,cycleCost]
    omega
  · rw [last_signal,triggers,chosen_size]; rfl

theorem loop (ha : M.table q b = some a) (h : Ready a.move w k m t) :
    ∃ ms ts, ts.length = t.length ∧ Ready a.move w 0 ms ts ∧
      (machine M).Sends ⟨q,b,.check⟩ (row m t)
        ⟨q,b,.pop⟩ (row ms ts) ((3*k+1)*(w.length+t.length+1))
        (selection k (w.length+t.length+1) m ms) true := by
  induction k generalizing m t with
  | zero =>
    have hc := check_step M q b m t
    rw [h.last] at hc
    have hh : Ready a.move w 0 m (half t) := by
      refine ⟨h.data,h.first,h.pick,h.size,?_,?_⟩
      · rw [half_size]; exact h.full
      · rw [half_marks,h.clock]; rfl
    refine ⟨m,half t,half_size t,hh,((machine M).single (running ha) hc).bound ?_ ?_ ?_⟩
    · simp [row_length,h.length]
    · simp [charge,triggers,h.clock,h.length,selection,splits]
    · rw [last_signal,triggers,h.clock]; rfl
  | succ k ih =>
    obtain ⟨ms,ts,ht,hr,hs⟩ := ih h.advance
    rw [half_size] at ht hs
    refine ⟨ms,ts,ht,hr,((round ha h).trans hs).bound ?_ ?_ rfl⟩
    · rw [← Nat.add_mul, show 3 + (3*k+1) = 3*(k+1)+1 by omega]
    · exact selection_succ _ _ _ _ hr.size

/-- At full capacity duplicate every clock cell. -/
def nextDepth (n k : ℕ) := if n = 2^k then k+1 else k

theorem resized (m : ℕ) (ht : t.length = 2^k) :
    copies (decide (m = t.length)) t = ticks (nextDepth m k) := by
  rw [copies,ticks,nextDepth,ht]
  by_cases hm : m = 2^k
  · simp [hm,Nat.pow_succ']
  · simp [hm]

def updated (a : Binary.Action Q) (m : List Record) :=
  Value.bit (other a.move) a.write :: remaining m

omit [DecidableEq Q] in
theorem update_length (a : Binary.Action Q) (m : List Record) :
    (updated a m).length = m.length + 1 := by simp [updated,remaining,content]

theorem update_row (ha : M.table q b = some a) (h : Ready a.move w 0 m t)
    (ht : t.length = 2^k) :
    let b' := (stack a.move w).headD false
    (machine M).Sends ⟨q,b,.pop⟩ (row m t)
      ⟨a.next,b',.check⟩ (beginRow (direction M a.next b') (updated a m) (nextDepth w.length k))
      (2*(w.length+t.length+1)+1)
      (28*(2*(w.length+t.length+1)+1) + 2*(b'.toNat + marks Record.size m))
      (decide (w.length = t.length)) := by
  have hp := pop_step M q b m t a ha
  have he := (h.first.pop h.pick).1
  rw [h.data] at he
  rw [he] at hp
  have hw := push_step M a.next ((stack a.move w).headD false) (pushed a :: m.map spend) t
  rw [h.after a,resized _ ht] at hw
  have h₁ := (machine M).single (by rfl) hp
  have h₂ := (machine M).single (by rfl) hw
  refine (h₁.trans h₂).bound ?_ ?_ ?_
  · simp only [row_length,length_cons,length_map,h.length]; omega
  · have hs : marks Record.size m ≤ 1 := h.size
    have hc := (h.first.selected h.pick).1
    rw [h.data] at hc
    have := Bool.toNat_le ((stack a.move w).headD false)
    rw [charge,charge,triggers,triggers,marks_cons,spend_size,hc]
    simp only [length_cons,length_map,h.length,pushed,Bool.toNat_false]
    omega
  · rw [last_signal,triggers]; exact h.after a

end UTMs.Binary14.Poly

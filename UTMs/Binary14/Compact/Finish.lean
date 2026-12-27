module

public import UTMs.Binary14.Compact.Generation

/-!
# Termination and the numerical answer

The first stop omits one increment and displaces all following blocks.
A delay of d carries a debt of 4+d steps. The sum of these debts and
the counter drops by one on each step. The final counter is three.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List Atom
open Result (Entry letters Short marks marks_cons)

variable {α : Type}

inductive Bill : List (Atom α) → ℕ → Prop
  | nil : Bill [] 0
  | cons {xs k} (d : Fin 5) : Bill xs k → Bill (delay d :: xs) (4+d.val+k)

theorem Bill.append {xs ys : List (Atom α)} {k j : ℕ} (h : Bill xs k) (g : Bill ys j) :
    Bill (xs ++ ys) (k+j) := by
  induction h with
  | nil => rw [nil_append, Nat.zero_add]; exact g
  | cons d _ ih => rw [cons_append, Nat.add_assoc]; exact .cons d ih

variable (G : Genera.Grammar α) (mark : α → Bool) [DecidableEq α]

theorem drain {xs : List (Atom α)} {k j q : ℕ}
    (h : Bill xs j) (hq : q < 4) (ht : q+j = 3+k) :
    runFor (rules G mark).tick k ⟨q,xs⟩ = some ⟨3,[]⟩ := by
  induction k generalizing q j xs with
  | zero =>
    cases h with
    | nil => rw [show q = 3 by omega]; rfl
    | cons => omega
  | succ k ih =>
    cases h with
    | nil => omega
    | @cons xs j d h =>
      rw [runFor, Rules.tick, Option.bind_some]
      have he : ∃ a, Bill ((rules G mark).out (.delay d) q) a ∧
          advance q (move G (.delay d)) + a + 1 = q + (4+d.val) := by
        by_cases hz : d.val = 0 ∧ q = 0
        · rw [Rules.out, show (rules G mark).move (.delay d) = move G (.delay d) from rfl,
            move, ite_eq_left hz.1, hz.2, hz.1, show count 0 .down = 0 from rfl]
          exact ⟨_, .nil, rfl⟩
        let e : Fin 5 := ⟨d.val-1, by omega⟩
        have hi : count q (move G (.delay d)) = 1 := by
          rw [move]; split <;> simp only [count, Counter.Shift.code] <;> omega
        have hr : (rules G mark).out (.delay d) q = [delay e] := by
          rw [Rules.out, show (rules G mark).move (.delay d) = move G (.delay d) from rfl, hi]
          rfl
        rw [hr]
        refine ⟨_, .cons e .nil, ?_⟩
        have ha := advance_count q (move G (.delay d))
        rw [hi, move] at ha
        rw [move]
        have hb : (e : ℕ) = d.val-1 := rfl
        split_ifs at ha ⊢ <;> simp only [Counter.Shift.code] at ha <;> omega
      obtain ⟨a,ha,he⟩ := he
      apply ih (h.append ha) (advance_lt _ _)
      change advance q (move G (.delay d)) + _ = _
      omega

def off (p : Bool) : ℕ := if p then 1 else 3

def charges (b : Bool) : List (Atom α) :=
  [delay (if b then 2 else 0), delay 0, delay 0, delay 0, delay 0]

theorem break_next (x : α) (p m : Bool) (hx : x ≠ G.stop) :
    pass (rules G mark) (off p) (first ⟨x,false,m⟩) = (off p, charges m) := by
  have he : (x == G.stop) = false := beq_eq_false_iff_ne.mpr hx
  cases m <;> cases p <;>
    simp only [first, Bool.false_eq_true, ↓reduceIte, pass, Rules.out,
      rules, move, write_cell, he] <;> rfl'

def fee (p : Bool) : List (Atom α) :=
  if p then [delay 3, delay 0, delay 0, delay 0, delay 0]
  else [delay 4, delay 0, delay 0, delay 0]

theorem break_first (p : Bool) :
    pass (rules G mark) (phase p) (first ⟨G.stop,false,false⟩) = (off p, fee p) := by
  cases p <;> simp only [first, Bool.false_eq_true, ↓reduceIte, pass, Rules.out,
    rules, move, write_cell, beq_self_eq_true] <;> rfl'

theorem break_tail (p : Bool) {es : List (Entry α)} (hs : Short es) (hn : G.stop ∉ letters es) :
    ∃ ys, pass (rules G mark) (off p) (row es) = (off p,ys) ∧
      Bill ys (20*es.length + 2*marks es) := by
  induction es with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons e es ih =>
    change G.stop ∉ e.letter :: letters es at hn
    rw [mem_cons, not_or] at hn
    obtain ⟨ys, hu, hv⟩ := ih (fun x hx => hs x (mem_cons_of_mem _ hx)) hn.2
    have hc : Bill (charges (α := α) e.marked) (20+2*e.marked.toNat) := by
      cases e.marked <;> exact .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))
    have he : pass (rules G mark) (off p) (first e) = (off p, charges e.marked) := by
      rcases e with ⟨x, b, m⟩
      have hb : b = false := hs _ mem_cons_self
      subst b
      exact break_next G mark x p m (Ne.symm hn.1)
    refine ⟨_, pass_append he hu, ?_⟩
    rw [length_cons, marks_cons, show 20*(es.length+1) + 2*(e.marked.toNat + marks es) =
      20+2*e.marked.toNat + (20*es.length + 2*marks es) by omega]
    exact hc.append hv

omit [DecidableEq α] in
theorem short_length {es : List (Entry α)} (hs : Short es) : (row es).length = 4*es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : (first e).length = 4 := by
      rw [first, ite_eq_right (by simp [hs _ mem_cons_self])]; rfl
    rw [row, flatMap_cons, length_append, he, ← row, ih (fun x hx => hs x (mem_cons_of_mem _ hx)),
      length_cons]
    omega

theorem terminate (p : Bool) {e : Entry α} {es : List (Entry α)}
    (hs : Short (e :: es)) (he : e.letter = G.stop) (hm : e.marked = false)
    (hn : G.stop ∉ letters es) :
    runFor (rules G mark).tick (24*(e :: es).length + (2*marks (e :: es) + p.toNat))
      ⟨phase p,row (e :: es)⟩ = some ⟨3,[]⟩ := by
  obtain ⟨ys,hu,hv⟩ := break_tail G mark p (fun x hx => hs x (mem_cons_of_mem _ hx)) hn
  have hb : pass (rules G mark) (phase p) (first e) = (off p,fee p) := by
    have h : e = ⟨G.stop,false,false⟩ := by
      cases e; simp_all [Short]
    rw [h]; exact break_first G mark p
  have hf : Bill (fee (α := α) p) (20+3*p.toNat) := by
    cases p
    · exact .cons _ (.cons _ (.cons _ (.cons _ .nil)))
    · exact .cons _ (.cons _ (.cons _ (.cons _ (.cons _ .nil))))
  have hr := pass_turn (pass_append hb hu)
  change runFor (rules G mark).tick (row (e :: es)).length ⟨phase p,row (e :: es)⟩ = _ at hr
  rw [short_length hs] at hr
  rw [show 24*(e :: es).length + (2*marks (e :: es) + p.toNat) = 4*(e :: es).length +
      (20*(e :: es).length + (2*marks (e :: es) + p.toNat)) by omega,
    runFor_add, hr, Option.bind_some]
  apply drain G mark (hf.append hv) (by cases p <;> decide)
  rw [length_cons, marks_cons, hm]
  cases p <;> simp only [off, Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Bool.toNat_true] <;>
    omega

end UTMs.Binary14.Compact

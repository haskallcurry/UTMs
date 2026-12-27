module

public import UTMs.Binary14.Solo.Execute

/-!
# Termination

The four header packets leave three drains and position zero or one.
All later commands decrease four times the queue length plus the
position by one. The queue becomes empty with three units left over.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List Slot
open Compact (advance advance_lt pass pass_run)

def cleanup (n : ℕ) (b : Bool) := 4*(4+n) + b.toNat - 3

theorem cleanup_bit (n : ℕ) (b : Bool) : cleanup n b % 2 = 0 ↔ b = true := by
  cases b <;> simp [cleanup] <;> omega

namespace Controller

variable {σ α : Type} [DecidableEq σ] [DecidableEq α] (P : Controller σ α)
  {s : σ} {b : Bool}

theorem header_stop (h : P.stop s = some b) :
    pass P.rules 0 (heads s .start) = (b.toNat,[drain,drain,drain]) := by
  cases b <;> simp only [heads,pass,rules,Compact.Rules.out,move,write_header,
    prefixMove,prefixWrite,h] <;> rfl'

def Drains (x : Slot σ α) := P.move x = .down ∧ P.write x = fun _ _ => drain

omit [DecidableEq σ] [DecidableEq α] in
theorem drains : P.Drains drain := ⟨rfl,rfl⟩

omit [DecidableEq σ] [DecidableEq α] in
theorem record_stop (h : P.stop s = some b) (x : α) : P.Drains (body s x .start) := by
  constructor
  · simp [move,h]
  · funext q t
    simp [write,h]

theorem countdown {xs : List (Slot σ α)} {n q : ℕ} (h : ∀ x ∈ xs, P.Drains x)
    (hq : q < 4) (ht : q+4*xs.length = 3+n) :
    runFor P.rules.tick n ⟨q,xs⟩ = some ⟨3,[]⟩ := by
  induction n generalizing q xs with
  | zero =>
    rw [show q = 3 by omega,eq_nil_of_length_eq_zero (show xs.length = 0 by omega)]
    rfl
  | succ n ih =>
    cases xs with
    | nil => simp at ht; omega
    | cons x xs =>
      obtain ⟨hm,hw⟩ := h x mem_cons_self
      rw [runFor,Compact.Rules.tick,Option.bind_some]
      refine ih ?_ (advance_lt _ _) ?_
      · intro y hy
        rcases mem_append.mp hy with hy|hy
        · exact h y (mem_cons_of_mem _ hy)
        obtain ⟨i,_,rfl⟩ := mem_map.mp hy
        change P.Drains (P.write x q i)
        rw [hw]
        exact P.drains
      · rw [length_append,Compact.Rules.length_out]
        rw [length_cons] at ht
        have ha := Compact.advance_count q (P.rules.move x)
        change P.rules.move x = .down at hm
        rw [hm,show Counter.Shift.down.code = 0 from rfl] at ha
        rw [hm]; omega

theorem halt (h : P.stop s = some b) (xs : List α) :
    runFor P.rules.tick (cleanup xs.length b) (start s xs) = some ⟨3,[]⟩ := by
  have he := pass_run (P.header_stop h) (records s .start xs)
  rw [show (heads (α := α) s .start).length = 4 from rfl] at he
  rw [start,show cleanup xs.length b = 4 + (4*xs.length+9+b.toNat) by unfold cleanup; omega,
    runFor_add,he,Option.bind_some]
  apply P.countdown
  · intro y hy
    simp only [records,mem_append,mem_map,mem_cons,not_mem_nil,or_false] at hy
    rcases hy with ⟨z,_,rfl⟩ | rfl | rfl | rfl
    · exact P.record_stop h z
    all_goals exact P.drains
  · have := Bool.toNat_le b; omega
  · simp [records]; omega

end Controller

end UTMs.Binary14.Solo

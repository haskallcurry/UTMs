module

public import UTMs.Binary14.Motion.Score
public import UTMs.Binary14.Motion.Transform

/-!
# Batching writes across a whole pass

One packet operation can remove only one label from the front. Until
the queue empties we can therefore process the entire current list.
Once every symbol is a zero delay, even the remaining passes can be
combined into one arithmetic operation.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open List
open Compact (Rules advance pass_turn)

variable {α : Type} {T : Rules α} {k q r : ℕ} {xs : List α}

theorem printed_succ (T : Rules α) (k q : ℕ) (x : α) (xs : List α) :
    printed T (k+1) ⟨q,x::xs⟩ = Stats.logical (T.raw x) ++
      printed T k ⟨advance q (T.move x),xs ++ T.out x q⟩ := rfl

theorem printed_add {c d : Counter.Cfg α} (h : runFor T.tick k c = some d) (n : ℕ) :
    printed T (k+n) c = printed T k c ++ printed T n d := by
  induction k generalizing c with
  | zero => cases h; rw [Nat.zero_add,printed,Timing.printed,Stats.nil_app]
  | succ k ih =>
    rcases c with ⟨q, _ | ⟨x,xs⟩⟩
    · cases h
    rw [runFor,Rules.tick,Option.bind_some] at h
    rw [Nat.succ_add,printed_succ,printed_succ,ih h,Stats.assoc]

theorem printed_pass (T : Rules α) (q : ℕ) (xs ys : List α) :
    printed T xs.length ⟨q,xs ++ ys⟩ = Stats.join (fun x => Stats.logical (T.raw x)) xs := by
  induction xs generalizing q ys with
  | nil => rfl
  | cons x xs ih =>
    rw [length_cons,cons_append,printed_succ,append_assoc,ih,Stats.join]

theorem length_le (h : runFor T.tick k ⟨q,xs⟩ = some ⟨r,[]⟩) : xs.length ≤ k := by
  induction k generalizing q xs with
  | zero => cases h; exact Nat.le_refl _
  | succ k ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      rw [runFor,Rules.tick,Option.bind_some] at h
      have hh := ih h
      rw [length_append] at hh
      rw [length_cons]; omega

def Stable (T : Rules α) (z : α) := ∀ q y, y ∈ T.out z q → y = z

theorem printed_constant {z : α} (hz : Stable T z) (hu : ∀ x ∈ xs, x = z)
    (h : runFor T.tick k ⟨q,xs⟩ = some ⟨r,[]⟩) :
    printed T k ⟨q,xs⟩ = Stats.repeated k (Stats.logical (T.raw z)) := by
  induction k generalizing q xs with
  | zero => simp [printed,Timing.printed,Stats.nil,Stats.repeated]
  | succ k ih =>
    cases xs with
    | nil => cases h
    | cons x xs =>
      have he := hu x mem_cons_self
      subst x
      rw [runFor,Rules.tick,Option.bind_some] at h
      rw [printed_succ,Stats.repeated_succ,ih _ h]
      intro x hx
      rcases mem_append.mp hx with ha | hb
      · exact hu x (mem_cons_of_mem _ ha)
      · exact hz q _ hb

variable [DecidableEq α]

def batch (T : Rules α) (f : α → Stats) (z : α) (k q : ℕ) (p : Phrase α) (a : Stats) : Stats :=
  if k = 0 then a
  else if p.symbols.all (· == z) then a ++ Stats.repeated k (f z)
  else
    let s := p.score f
    if 0 < s.length ∧ s.length ≤ k then
      let v := Phrase.turn T q p
      batch T f z (k-s.length) v.1 v.2 (a ++ s.written)
    else a
termination_by k
decreasing_by
  change k - s.length < k
  omega

theorem batch_ok {f : α → Stats} {z : α} (hz : Stable T z)
    (hf : ∀ x, f x = Stats.logical (T.raw x))
    {p : Phrase α} (h : runFor T.tick k ⟨q,p.expand⟩ = some ⟨r,[]⟩) (a : Stats) :
    batch T f z k q p a = a ++ printed T k ⟨q,p.expand⟩ := by
  induction k using Nat.strong_induction_on generalizing q p a with
  | ind k ih =>
    rw [batch]
    split
    · rename_i h₀
      rw [h₀,printed,Timing.printed,Stats.app_nil]
    · rename_i h₀
      split
      · rename_i he
        rw [hf,printed_constant hz _ h]
        exact fun x hx => eq_of_beq (all_eq_true.mp he x (Phrase.mem_symbols hx))
      have hl := length_le h
      have hp : 0 < p.expand.length := by
        cases hh : p.expand with
        | nil =>
          rw [hh] at h
          cases k with
          | zero => contradiction
          | succ => cases h
        | cons => exact Nat.succ_pos _
      have hv := pass_turn (Phrase.turn_ok T q p)
      have hr := h
      rw [← Nat.add_sub_of_le hl,runFor_add,hv,Option.bind_some] at hr
      have he := printed_add hv (k-p.expand.length)
      have hh := printed_pass T q p.expand []
      rw [append_nil] at hh
      rw [Nat.add_sub_of_le hl,hh] at he
      simp only [Phrase.score_ok,ite_eq_left (And.intro hp hl)]
      rw [ih _ (by omega) hr,Stats.assoc,he,funext hf]

end UTMs.Binary14.Motion

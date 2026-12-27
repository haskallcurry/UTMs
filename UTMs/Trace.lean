module

public import UTMs.Simulation

/-!
# Increasing observation times for a simulation

Choose one schedule for the whole run. If a source step is undefined,
allow the target to finish cleanup and schedule the next observation
after its own last configuration. Both runs then have value none.
-/

@[expose] public section

namespace UTMs

open StateTransition

variable {α β : Type*} {f : α → Option α} {g : β → Option β} {R : α → β → Prop}

theorem runFor_of_reaches {a b : α} (h : Reaches f a b) : ∃ n, runFor f n a = some b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | tail _ h ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n+1, ?_⟩
    rw [runFor_add, hn, Option.bind_some, runFor, show f _ = some _ from h]
    rfl

theorem runFor_of_reaches₁ {a b : α} (h : Reaches₁ f a b) :
    ∃ n, 0 < n ∧ runFor f n a = some b := by
  obtain ⟨u, hu, hr⟩ := Relation.TransGen.head'_iff.mp h
  obtain ⟨n, hn⟩ := runFor_of_reaches hr
  exact ⟨n+1, by omega, by rw [runFor, show f a = some u from hu, Option.bind_some, hn]⟩

namespace Simulates

theorem next_time (h : Simulates f g R) {a : α} {b : β} {n m : ℕ}
    (hs : Option.Rel R (runFor f n a) (runFor g m b)) :
    ∃ k, m < k ∧ Option.Rel R (runFor f (n+1) a) (runFor g k b) := by
  suffices ∀ {x y}, Option.Rel R x y → ∃ k, 0 < k ∧
      Option.Rel R (x.bind (runFor f 1)) (y.bind (runFor g k)) by
    obtain ⟨k, hk, hr⟩ := this hs
    exact ⟨m+k, Nat.lt_add_of_pos_right hk, by rw [runFor_add, runFor_add]; exact hr⟩
  intro x y he
  cases he with
  | none => exact ⟨1, by decide, .none⟩
  | @some a b hab =>
    cases ha : f a with
    | none =>
      obtain ⟨u, hu, hh⟩ := UTMs.halts_iff.mp (h.stop hab ha)
      obtain ⟨k, hk⟩ := runFor_of_reaches hu
      refine ⟨k+1, by omega, ?_⟩
      rw [Option.bind_some, Option.bind_some, runFor_add, hk, Option.bind_some,
        runFor, ha, runFor, hh]
      exact .none
    | some c =>
      obtain ⟨u, hu, hr⟩ := h.step hab ha
      obtain ⟨k, hk, hh⟩ := runFor_of_reaches₁ hr
      refine ⟨k, hk, ?_⟩
      rw [Option.bind_some, Option.bind_some, hh, runFor, ha]
      exact .some hu

theorem schedule (h : Simulates f g R) {a : α} {b : β} (hs : R a b) :
    ∃ time : ℕ → ℕ, time 0 = 0 ∧ StrictMono time ∧
      ∀ n, Option.Rel R (runFor f n a) (runFor g (time n) b) := by
  let I := fun n => {m : ℕ // Option.Rel R (runFor f n a) (runFor g m b)}
  let first : I 0 := ⟨0, .some hs⟩
  let next := fun (n : ℕ) (u : I n) => h.next_time u.property
  let times := Nat.rec (motive := I) first
    (fun n u => ⟨Classical.choose (next n u), (Classical.choose_spec (next n u)).2⟩)
  refine ⟨fun n => (times n).val, rfl, strictMono_nat_of_lt_succ ?_, fun n => (times n).property⟩
  intro n
  exact (Classical.choose_spec (next n (times n))).1

end Simulates

end UTMs

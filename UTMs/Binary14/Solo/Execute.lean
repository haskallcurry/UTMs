module

public import UTMs.Binary14.Solo.Pass

/-!
# Executing a scan

Each input packet is processed four times. Each full set of four
signals produces one temporary packet which survives for two passes.
The scan cost is even, also when a new record is inserted.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List Parity

variable {α β : Type}

theorem scan_size (f : α → Bool) (g : α → ℕ → β) (q : ℕ) (xs : List α) :
    (scanFrom f g q xs).length = xs.length := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => rw [scanFrom,length_cons,length_cons,ih]

def charge (n a : ℕ) := 4*(4+n) + 2*(a/4)

namespace Controller

open Compact (pass_append pass_turn)

variable {σ : Type} [DecidableEq σ] [DecidableEq α] (P : Controller σ α)

def Sends (s : σ) (xs : List α) (s' : σ) (ys : List α) (k : ℕ) :=
  runFor P.rules.tick k (start s xs) = some (start s' ys)

theorem one {s s' : σ} {xs ys : List α} (h : P.stop s = none)
    (he : P.step s xs = (s',ys)) :
    P.Sends s xs s' ys (charge xs.length (marks (P.signal s) xs)) := by
  rw [step] at he
  cases he
  let p := marks (P.signal s) xs % 4
  have hp : p < 4 := Nat.mod_lt _ (by decide)
  obtain ⟨vs,ws,hv,hw,ha,hb,hc⟩ := P.passes h xs 0 p (by decide) hp
  simp only [Nat.zero_add] at hv hw ha hc
  let zs := sweep (P.signal s) (fun x b => P.edit s x b p) xs
  have h₁ := pass_turn (pass_append (P.header_start h) ha)
  have h₂ := pass_turn (pass_append (P.header_wait s p hp) hb)
  have h₃ := pass_turn (pass_append (P.header_trim s p hp) hc)
  have h₄ := pass_turn (pass_append (P.header_reset s p hp) (P.records_reset (P.next s p) zs))
  have hl (k : Header) : (heads (α := α) s k).length = 4 := rfl
  have hr (k : Phase) (t : σ) (us : List α) : (records t k us).length = us.length := by
    simp [records]
  have hz : zs.length = xs.length := scan_size _ _ _ _
  rw [length_append,hl,hr] at h₁
  rw [length_append,hl,hv] at h₂
  rw [length_append,hl,hw] at h₃
  rw [length_append,hl,hr,hz,append_assoc,← show
      records (P.next s p) .start ((P.push s p).toList ++ zs) =
        records (P.next s p) .start (P.push s p).toList ++ records (P.next s p) .start zs
        from map_append] at h₄
  have hc : charge xs.length (marks (P.signal s) xs) =
      (4+xs.length) + ((4+vs.length) + ((4+ws.length) + (4+xs.length))) := by
    rw [hv,hw,charge]; omega
  rw [Sends,hc,hv,hw,start,runFor_add,h₁,Option.bind_some,runFor_add,h₂,Option.bind_some,
    runFor_add,h₃,Option.bind_some]
  exact h₄

variable {P} {s s' s'' : σ} {xs ys zs : List α} {m n : ℕ}

theorem Sends.trans (h : P.Sends s xs s' ys m) (g : P.Sends s' ys s'' zs n) :
    P.Sends s xs s'' zs (m+n) := by
  rw [Sends,runFor_add,h,Option.bind_some]
  exact g

end Controller

end UTMs.Binary14.Solo

module

public import UTMs.Binary14.Parity.Pass

/-!
# Draining a row and returning a bit

Every remaining slot costs four moves of the packet machine. One
extra stationary update on the first slot toggles the result parity.
-/

@[expose] public section

namespace UTMs.Binary14.Parity.Gate

open List Slot
open Compact (advance phase)

variable {α : Type}

inductive Debt : List (Slot α) → ℕ → Prop
  | nil : Debt [] 0
  | cons {xs k} (b : Bool) : Debt xs k → Debt (drain b :: xs) (4+b.toNat+k)

theorem Debt.append {xs ys : List (Slot α)} {k j : ℕ} (h : Debt xs k) (g : Debt ys j) :
    Debt (xs ++ ys) (k+j) := by
  induction h with
  | nil => rw [nil_append,Nat.zero_add]; exact g
  | cons b _ ih => rw [cons_append,Nat.add_assoc]; exact .cons b ih

theorem charge_debt (b : Bool) : Debt (α := α) (charge b) (16+b.toNat) := by
  cases b <;> exact .cons _ (.cons _ (.cons _ (.cons _ .nil)))

variable (G : Gate α)

theorem debt {ys : List (α × Bool)} {p : Bool} {ds : List Bool}
    (h : G.results p ys = ds.map Output.finish) :
    Debt (G.groups p ys 0) (16*ys.length + ds.count true) := by
  induction ys generalizing ds with
  | nil =>
    cases ds with
    | nil => exact .nil
    | cons => cases h
  | cons y ys ih =>
    cases ds with
    | nil => cases h
    | cons d ds =>
      rw [results,map_cons,map_cons,cons.injEq,← results,out] at h
      rw [groups,flatMap_cons,← groups,group,h.1,length_cons,count_cons]
      have hd := (charge_debt (α := α) d).append (ih h.2)
      cases d <;> simp only [Bool.toNat_false,Bool.toNat_true,beq_self_eq_true,↓reduceIte] at hd ⊢ <;> convert hd using 1 <;> simp <;> omega

variable [DecidableEq α]

theorem drain_one (d : Bool) (q : ℕ) (hq : q < 4) :
    ∃ a, Debt (G.rules.out (drain d) q) a ∧
        advance q (G.rules.move (.drain d)) + a + 1 = q + (4+d.toNat) := by
  rcases q with _ | _ | _ | _ | q
  all_goals try omega
  all_goals cases d
  all_goals first
    | refine ⟨0,?_,by rfl'⟩
      rw [show G.rules.out (drain false) 0 = [] by rfl']
      exact .nil
    | refine ⟨4,?_,by rfl'⟩
      convert Debt.cons (α := α) false .nil using 1 <;> rfl'

theorem countdown {xs : List (Slot α)} {n j q : ℕ} (h : Debt xs j) (hq : q < 4)
    (ht : q+j = 3+n) : runFor G.rules.tick n ⟨q,xs⟩ = some ⟨3,[]⟩ := by
  induction n generalizing q j xs with
  | zero =>
    cases h with
    | nil => rw [show q = 3 by omega]; rfl
    | cons => omega
  | succ n ih =>
    cases h with
    | nil => omega
    | cons d h =>
      rw [runFor, Compact.Rules.tick, Option.bind_some]
      obtain ⟨a,ha,he⟩ := G.drain_one d q hq
      exact ih (h.append ha) (Compact.advance_lt _ _) (by omega)

theorem process_stop {xs : List α} {b p result : Bool}
    (h : G.process b xs = (p,.finish result :: replicate (xs.length-1) (.finish false))) :
    ∃ k, k ≤ 30*xs.length ∧ (k%2 = 0 ↔ result = true) ∧
      k + 3 = 28*xs.length + (xs.map G.signal).count true + b.toNat + p.toNat + result.toNat ∧
      runFor G.rules.tick k (initial b xs) = some ⟨3,[]⟩ := by
  rw [process] at h
  cases hs : G.scanFrom b xs with
  | mk r ys =>
    rw [hs] at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl,he⟩ := h
    have hl := G.scan_size hs
    have hpos : 0 < xs.length := by
      have := congrArg List.length he
      simp only [results,length_map,length_cons,length_replicate] at this
      omega
    let ds := result :: replicate (xs.length-1) false
    have hd : G.results r ys = ds.map Output.finish := by simp [ds,he]
    have hc : ds.count true = result.toNat := by cases result <;> simp [ds,count_replicate]
    have hb := G.debt hd
    rw [hc,hl] at hb
    let m := phase r + (16*xs.length+result.toNat) - 3
    have hq : phase r + (16*xs.length+result.toNat) = 3+m := by unfold m; omega
    obtain ⟨n,_,h₁,h₂,hcost,hn⟩ := G.prepare hs
    refine ⟨n+m,?_,?_,?_,?_⟩
    · have := Bool.toNat_le result
      cases r <;> simp [phase] at hq <;> omega
    · cases r <;> cases result <;> simp [phase] at hq ⊢ <;> omega
    · cases r <;> simp [phase] at hcost hq ⊢ <;> omega
    · rw [runFor_add,hn,Option.bind_some,G.countdown hb (Compact.phase_lt r) hq]

end UTMs.Binary14.Parity.Gate

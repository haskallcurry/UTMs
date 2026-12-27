module

public import UTMs.Binary14.Parity.Controller

/-!
# Executing sequences of scans

The cost bound counts letters including the header. Each scan costs
at most 36 packet operations per letter and preserves the parity of
the accumulated cost. The final cleanup returns the bit chosen by
the control state.
-/

@[expose] public section

namespace UTMs.Binary14.Parity.Controller

open List Letter

variable {σ α : Type} (P : Controller σ α)

theorem process_live (s : σ) (xs : List α) (h : P.stop s = none) (b : Bool) :
    ∃ p vs, P.gate.process b (row b s xs) = (p,vs) ∧ (∀ v ∈ vs, v.active) ∧
      vs.flatMap Output.letters = row p (P.step s xs).1 (P.step s xs).2 := by
  rw [P.process,step]
  cases scan (P.signal s) false xs with
  | mk p ys =>
    refine ⟨_,_,rfl,?_,?_⟩
    · simp only [mem_cons,mem_map]
      rintro v (rfl | ⟨y,_,rfl⟩)
      · rw [emit,h]
        cases P.push s p <;> trivial
      · rw [emit,h]; exact output_active _ _
    · simp only [row,update,issue,emit,h,flatMap_cons,map_append,map_flatMap,flatMap_map,
        output_letters]
      cases P.push s p <;> rfl

theorem process_halt (s : σ) (xs : List α) {d : Bool} (h : P.stop s = some d) (b : Bool) :
    ∃ p, P.gate.process b (row b s xs) =
      (p,.finish d :: replicate ((row b s xs).length - 1) (.finish false)) := by
  rw [P.process]
  generalize hy : scan (P.signal s) false xs = z
  rcases z with ⟨p,ys⟩
  have hl : ys.length = xs.length := by
    have he := P.scan_body s false xs
    rw [hy] at he
    simpa using P.gate.scan_size he
  refine ⟨p,?_⟩
  simp [row_length,emit,h,hl,map_const']

theorem signals (b : Bool) (s : σ) (xs : List α) :
    ((row b s xs).map P.gate.signal).count true = b.toNat + marks (P.signal s) xs := by
  rw [← marks,row,marks_cons,marks,marks,map_map]; rfl

/-- Each pair of signals adds two operations. The parity left in the
counter contributes a correction at each end of a sequence of scans. -/
def charge (s : σ) (xs : List α) :=
  28*(xs.length+1) + 2*((marks (P.signal s) xs+1)/2)

variable [DecidableEq σ] [DecidableEq α]

/-- At least one real step, an even total, a uniform upper bound and
an exact count. The six operations per extra letter and the two per
residual parity bit cancel at intermediate boundaries. -/
def Sends (s : σ) (xs : List α) (s' : σ) (xs' : List α) (cost work : ℕ) (p : Bool) :=
  ∀ b, ∃ n, 0 < n ∧ n ≤ 36*cost ∧ n%2 = 0 ∧
    n + 2*p.toNat + 6*xs.length = 2*b.toNat + 6*xs'.length + work ∧
    runFor P.gate.rules.tick n (start b s xs) = some (start p s' xs')

theorem single {s s' : σ} {xs xs' : List α} (h : P.stop s = none)
    (he : P.step s xs = (s',xs')) :
    P.Sends s xs s' xs' (xs.length+1) (P.charge s xs) (scan (P.signal s) false xs).1 := by
  intro b
  obtain ⟨p,vs,hp,ha,hv⟩ := P.process_live s xs h b
  obtain ⟨n,h₀,h₁,h₂,hc,hn⟩ := P.gate.process_run hp ha
  rw [row_length] at h₀ h₁
  rw [hv,he] at hn hc
  rw [row_length,row_length,P.signals] at hc
  dsimp only at hc
  have hl := congrArg Prod.fst hp
  rw [P.process] at hl
  change (scan (P.signal s) false xs).1 = p at hl
  rw [hl]
  refine ⟨n,by omega,h₁,h₂,?_,hn⟩
  have := Bool.toNat_le p
  unfold charge
  omega

variable {P} {s s' s'' : σ} {xs xs' xs'' : List α} {k j e f : ℕ} {p q : Bool}

theorem Sends.trans (h : P.Sends s xs s' xs' k e p) (g : P.Sends s' xs' s'' xs'' j f q) :
    P.Sends s xs s'' xs'' (k+j) (e+f) q := by
  intro b
  obtain ⟨n,h₀,h₁,h₂,hc,hn⟩ := h b
  obtain ⟨m,g₀,g₁,g₂,gc,hm⟩ := g p
  refine ⟨n+m,by omega,by omega,by omega,by omega,?_⟩
  rw [runFor_add,hn,Option.bind_some,hm]

theorem Sends.bound (h : P.Sends s xs s' xs' k e p) (hle : k ≤ j) (he : e = f) (hp : p = q) :
    P.Sends s xs s' xs' j f q := by
  subst q
  intro b
  obtain ⟨n,h₀,h₁,h₂,hc,hn⟩ := h b
  exact ⟨n,h₀,by omega,h₂,by omega,hn⟩

theorem halt (P : Controller σ α) (s : σ) (xs : List α) {d : Bool} (h : P.stop s = some d)
    (b : Bool) :
    ∃ k, k ≤ 30*(xs.length+1) ∧ (k%2 = 0 ↔ d = true) ∧
      k + 3 = 2*b.toNat + P.charge s xs + d.toNat ∧
      runFor P.gate.rules.tick k (start b s xs) = some ⟨3,[]⟩ := by
  obtain ⟨p,hp⟩ := P.process_halt s xs h b
  obtain ⟨k,hk,hb,hc,hr⟩ := P.gate.process_stop hp
  rw [row_length] at hk hc
  rw [P.signals] at hc
  have := Bool.toNat_le p
  refine ⟨k,hk,hb,?_,hr⟩
  unfold charge
  cases d <;> simp at hb hc ⊢ <;> omega

end UTMs.Binary14.Parity.Controller

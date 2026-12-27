module

public import UTMs.Binary14.Parity.Scan

/-!
# One parity scan takes seven packet passes

Each input letter costs at most 36 packet operations. The parity of
the cost is always even. This leaves one bit free in the final count.
-/

@[expose] public section

namespace UTMs.Binary14.Parity

open List

variable {α : Type}

def Output.active : Output α → Prop
  | .one _ | .two _ _ => True
  | .finish _ => False

namespace Gate

open Compact (phase pass pass_turn)

variable (G : Gate α)

def liveRow (ys : List (α × Bool)) (p : Bool) :=
  ∀ y ∈ ys, G.liveOut y.1 y.2 p

def steps (ys : List (α × Bool)) (p : Bool) :=
  (G.groups p ys 0).length + (G.groups p ys 1).length +
  (G.groups p ys 2).length + (G.groups p ys 3).length

theorem steps_bound (ys : List (α × Bool)) (p : Bool) :
    G.steps ys p ≤ 22*ys.length ∧ G.steps ys p % 2 = 0 := by
  induction ys with
  | nil => simp [steps,groups]
  | cons y ys ih =>
    have he (k : Fin 4) : (G.groups p (y::ys) k).length =
        (G.group y.1 y.2 p k).length + (G.groups p ys k).length := length_append
    unfold steps at ih ⊢
    rw [he,he,he,he,length_cons]
    unfold group
    cases G.emit y.1 y.2 p <;> simp [larger,charge] <;> omega

/-- Unsplit letters take 16 operations. Splitting adds 1+2+3. -/
theorem steps_count (ys : List (α × Bool)) (p : Bool)
    (h : ∀ v ∈ G.results p ys, v.active) :
    G.steps ys p = 10*ys.length + 6*((G.results p ys).flatMap Output.letters).length := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [results,map_cons,← results] at h ⊢
    have ha := h _ mem_cons_self
    specialize ih fun v hv => h v (mem_cons_of_mem _ hv)
    have he (k : Fin 4) : (G.groups p (y::ys) k).length =
        (G.group y.1 y.2 p k).length + (G.groups p ys k).length := length_append
    unfold steps at ih ⊢
    rw [he,he,he,he,length_cons,flatMap_cons,length_append]
    unfold group
    unfold out at ha ⊢
    cases hemit : G.emit y.1 y.2 p <;>
      simp [hemit,Output.active,Output.letters,larger] at ha ih ⊢ <;> omega

theorem live_row {ys : List (α × Bool)} {p : Bool}
    (h : ∀ v ∈ G.results p ys, v.active) : G.liveRow ys p := by
  intro y hy
  have ha := h (G.out p y) (mem_map_of_mem hy)
  unfold out at ha
  unfold liveOut
  cases he : G.emit y.1 y.2 p <;> simp_all [Output.active]

variable [DecidableEq α]

theorem four {ys : List (α × Bool)} {p : Bool} (h : G.liveRow ys p) :
    runFor G.rules.tick (G.steps ys p) ⟨phase p,G.groups p ys 0⟩ =
      some (initial p ((G.results p ys).flatMap Output.letters)) := by
  have hg (k : Fin 4) :
      pass G.rules (phase p) (G.groups p ys k) =
        (phase p,ys.flatMap fun y => G.grown y.1 y.2 p k) :=
    G.pass_groups _ _ ys fun y hy => G.pass_grow _ _ _ k (h y hy)
  have last : (ys.flatMap fun y => G.grown y.1 y.2 p 3) =
      ((G.results p ys).flatMap Output.letters).flatMap start := by
    simp [results,out,flatMap_map,flatMap_assoc,grown]
  have h₃ := pass_turn (hg 3)
  rw [last] at h₃
  have h₀ : pass G.rules (phase p) (G.groups p ys 0) = (phase p,G.groups p ys 1) := hg 0
  have h₁ : pass G.rules (phase p) (G.groups p ys 1) = (phase p,G.groups p ys 2) := hg 1
  have h₂ : pass G.rules (phase p) (G.groups p ys 2) = (phase p,G.groups p ys 3) := hg 2
  rw [steps,runFor_add,runFor_add,runFor_add,pass_turn h₀,Option.bind_some,
    pass_turn h₁,Option.bind_some,pass_turn h₂,Option.bind_some,h₃]
  rfl

def process (b : Bool) (xs : List α) :=
  let v := G.scanFrom b xs
  (v.1,G.results v.1 v.2)

theorem process_run {xs : List α} {b p : Bool} {vs : List (Output α)}
    (hp : G.process b xs = (p,vs)) (ha : ∀ v ∈ vs, v.active) :
    ∃ n, 4*xs.length ≤ n ∧ n ≤ 36*xs.length ∧ n%2 = 0 ∧
      n + p.toNat = 22*xs.length + 6*(vs.flatMap Output.letters).length +
        (xs.map G.signal).count true + b.toNat ∧
      runFor G.rules.tick n (initial b xs) = some (initial p (vs.flatMap Output.letters)) := by
  rw [process] at hp
  cases hs : G.scanFrom b xs with
  | mk r ys =>
    rw [hs] at hp
    cases hp
    dsimp only at *
    obtain ⟨n,h₁,h₂,hn,hc,hr⟩ := G.prepare hs
    have := G.scan_size hs
    have := G.steps_count ys r ha
    have := G.steps_bound ys r
    refine ⟨n+G.steps ys r,by omega,by omega,by omega,by omega,?_⟩
    rw [runFor_add,hr,Option.bind_some,G.four (G.live_row ha)]

end Gate

end UTMs.Binary14.Parity

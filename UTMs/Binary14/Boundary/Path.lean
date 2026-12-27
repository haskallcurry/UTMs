module

public import UTMs.Binary14.Boundary.Machine

/-!
# Paths with exact times and D0 counts
-/

@[expose] public section

namespace UTMs.Binary14.Boundary

open StateTransition

abbrev logStep (p : Mode) := Watch.logged (tm p).step
abbrev Bits := List Bool

def Path (p : Mode) (n : ℕ) (x y : Config × ℕ) := runFor (logStep p) n x = some y

namespace Path

variable {p : Mode} {x y z : Config × ℕ} {n m : ℕ}

theorem refl : Path p 0 x x := rfl
theorem single (h : logStep p x = some y) : Path p 1 x y := by rw [Path,runFor,h]; rfl

theorem trans (h : Path p n x y) (k : Path p m y z) : Path p (n+m) x z := by
  rw [Path,runFor_add,show runFor _ _ x = some y from h]
  exact k

theorem head (h : logStep p x = some y) (k : Path p n y z) : Path p (n+1) x z := by
  rw [Path,runFor,h]
  exact k

theorem tail (k : Path p n x y) (h : logStep p y = some z) : Path p (n+1) x z :=
  k.trans (.single h)

theorem strict (h : Path p n x y) (hn : 0 < n) : Reaches₁ (logStep p) x y := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Path,runFor] at h
    obtain ⟨u,hu,hr⟩ := Option.bind_eq_some_iff.mp h
    exact Relation.TransGen.trans_left (.single hu) (reaches_of_runFor hr)

end Path

def turnDelay : Mode → ℕ
  | none => 0
  | some (.past _) => 6
  | some (.tip .lv _) => 4
  | some (.tip _ _) => 2

def haltDelay : Mode → ℕ
  | none => 0
  | some (.past _) => 1
  | some (.tip _ _) => 2

end UTMs.Binary14.Boundary

module

public import UTMs.Binary13.Factory

/-!
# Whole rows

A header train cancels the last scan's parity. The growth reserve
and the stack records follow it, with a final marker at the right.
-/

@[expose] public section

namespace UTMs.Binary13.Plan

open List

variable {σ α : Type} {P : Plan σ α}

def line (a b c : Line σ α) (d : Tile σ α) := a ++ b ++ c ++ [d]

def layout (r h : ℕ) (s : σ) (bs : List Bool) (xs : Storage α) :=
  line (idle r h (.start s) .head .corner) (bay r (.start s) bs)
    (rack r (.start s) xs) (put (.start s) .tail)

def Travel (D : P.Hardware) (b : Bool) (xs : Line σ α) (c : Bool) (ys : Line σ α) :=
  D.period.Row (D.offset b none) (D.write xs) (D.offset c none) (D.write ys)

variable {D : P.Hardware}

theorem Travel.trans {a b c : Bool} {xs ys zs : Line σ α}
    (h : Travel D a xs b ys) (g : Travel D b ys c zs) : Travel D a xs c zs :=
  Period.Row.trans h g

theorem travel {a b c : Bool} {x z z' : Tile σ α} {hs fs rs hs' fs' rs' : Line σ α}
    (h : Cross D a (x::hs) b hs') (g : Cross D b fs b fs')
    (r : Cross D b rs c rs') (t : Cross D c [z] c [z']) :
    Travel D a (line (x::hs) fs rs z) c (line hs' fs' rs' z') := by
  apply Across.row (((h.append g).append r).append t)
  simp

/-- Ignore spare counts and the particular three bits at a row boundary. -/
def Runs (D : P.Hardware) (s : σ) (bs : List Bool) (xs : List α)
    (t : σ) (cs : List Bool) (ys : List α) :=
  ∀ h vs, values vs = xs → ∃ k ws, values ws = ys ∧
    Travel D false (layout D.r h s bs vs) false (layout D.r k t cs ws)

def Ends (D : P.Hardware) (s : σ) (bs : List Bool) (xs : List α) :=
  ∀ h vs, values vs = xs → D.period.Ends 0 (D.write (layout D.r h s bs vs))

variable {s t u : σ} {bs cs ds : List Bool} {xs ys zs : List α}

theorem Runs.trans (h : Runs D s bs xs t cs ys) (g : Runs D t cs ys u ds zs) :
    Runs D s bs xs u ds zs := by
  intro k vs hv
  obtain ⟨k',ws,hw,h₁⟩ := h k vs hv
  obtain ⟨k'',us,hu,h₂⟩ := g k' ws hw
  exact ⟨_,_,hu,h₁.trans h₂⟩

theorem Runs.ends (h : Runs D s bs xs t cs ys) (g : Ends D t cs ys) :
    Ends D s bs xs := by
  intro k vs hv
  obtain ⟨k',ws,hw,h₁⟩ := h k vs hv
  rw [Travel,D.zero] at h₁
  exact h₁.ends (g _ _ hw)

end UTMs.Binary13.Plan

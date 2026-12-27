module

public import UTMs.Simulation

/-!
# Bounded execution with an optional stopping condition

Return the first selected configuration, the first halted configuration,
or the configuration at the step limit, whichever occurs first.
-/

@[expose] public section

namespace UTMs.Binary14.Bounded

variable {α : Type} (f : α → Option α) (stop : α → Bool)

/-- Tail-recursive search with a source step budget. -/
def search : ℕ → ℕ → α → ℕ × α
  | 0, t, c => (t,c)
  | fuel+1, t, c =>
    if stop c then (t,c)
    else match f c with
      | none => (t,c)
      | some d => search fuel (t+1) d

theorem search_spec (fuel t : ℕ) (c : α) :
    let p := search f stop fuel t c
    ∃ j ≤ fuel, p.1 = t+j ∧ runFor f j c = some p.2 ∧
      (stop p.2 = true ∨ f p.2 = none ∨ j = fuel) := by
  induction fuel generalizing t c with
  | zero => exact ⟨0, le_rfl, rfl, rfl, .inr (.inr rfl)⟩
  | succ fuel ih =>
    rw [search]
    split
    · exact ⟨0, Nat.zero_le _, rfl, rfl, .inl (by assumption)⟩
    · cases hs : f c with
      | none => exact ⟨0, Nat.zero_le _, rfl, rfl, .inr (.inl hs)⟩
      | some d =>
        obtain ⟨j, hj, he, hr, h⟩ := ih (t+1) d
        refine ⟨j+1, Nat.succ_le_succ hj, ?_, ?_, ?_⟩
        · exact he.trans (by omega)
        · rw [runFor, hs]; exact hr
        · exact h.imp_right (fun hs => hs.imp_right (congrArg Nat.succ))

theorem present {α β γ : Type} {s : Part α} {d : β} {f : α → γ} {g : β → γ}
    (h : s.map f = (Part.ofOption (some d)).map g) : ∃ c, c ∈ s :=
  Part.dom_iff_mem.mp ((congrArg Part.Dom h).mpr trivial)

end UTMs.Binary14.Bounded

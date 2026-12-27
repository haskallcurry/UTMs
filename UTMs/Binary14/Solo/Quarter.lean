module

public import UTMs.Binary14.Solo.Execute

/-!
# Keeping every fourth marked position

Starting with the first mark rounds up and keeps the nearest
candidate. Starting with the fourth rounds down. Neither operation
disturbs any field preserved by the local update.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List Parity

variable {α β γ : Type}

def keep (first : Bool) (x : Bool) (q : ℕ) := x && q == (if first then 0 else 3)

theorem quarter (f : α → Bool) (g : α → ℕ → α) (first : Bool)
    (h : ∀ x q, f (g x q) = keep first (f x) q) (xs : List α) :
    marks f (sweep f g xs) = (marks f xs + 3*first.toNat)/4 := by
  suffices ∀ q, q < 4 → marks f (scanFrom f g q xs) =
      (marks f xs + (q+3*first.toNat)%4)/4 by
    cases first <;> exact this 0 (by decide)
  induction xs with
  | nil =>
    intro q hq
    simp [marks,scanFrom]
  | cons x xs ih =>
    intro q hq
    rw [scanFrom,marks_cons,marks_cons,ih _ (Nat.mod_lt _ (by decide)),h]
    rcases q with _ | _ | _ | _ | q
    all_goals try omega
    all_goals cases first <;> cases f x <;> simp [keep] <;> omega

theorem preserve (f : α → Bool) (g : α → ℕ → β) (u : β → γ) (v : α → γ)
    (h : ∀ x q, u (g x q) = v x) (xs : List α) :
    (sweep f g xs).map u = xs.map v := by
  suffices ∀ q, (scanFrom f g q xs).map u = xs.map v from this 0
  induction xs with
  | nil => intro q; rfl
  | cons x xs ih =>
    intro q
    rw [scanFrom,map_cons,map_cons,h,ih]

theorem constant (f : α → Bool) (g : α → β) (xs : List α) :
    sweep f (fun x _ => g x) xs = xs.map g := by
  simpa using preserve f (fun x _ => g x) id g (by intros; rfl) xs

end UTMs.Binary14.Solo

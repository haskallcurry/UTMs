module

public import UTMs.Binary14.Poly.Machine

/-!
# Keeping alternate marked positions

Keeping the first, third and following odd marks rounds the count up.
Keeping the second, fourth and following even marks rounds it down.
All unmarked fields stay in their original order.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List Parity

variable {α β : Type}

theorem marks_le (f : α → Bool) (xs : List α) : marks f xs ≤ xs.length := by
  simpa [marks] using count_le_length (a := true) (l := xs.map f)

theorem parity (f : α → Bool) (b : Bool) (xs : List α) :
    (scan f b xs).1 = decide ((b.toNat + marks f xs)%2 = 1) := by
  induction xs generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    rw [scan,marks_cons]
    dsimp only
    rw [ih]
    cases b <;> cases f x <;> simp
    omega

theorem scan_size (f : α → Bool) (b : Bool) (xs : List α) :
    (scan f b xs).2.length = xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [scan]
    dsimp only
    rw [length_cons,ih,length_cons]

theorem scan_map_left (f : α → Bool) (b : Bool) (xs : List α) (g : α → β) :
    (scan f b xs).2.map (fun x => g x.1) = xs.map g := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [scan]
    dsimp only
    rw [map_cons,map_cons,ih]

theorem scan_none (xs : List α) (b : Bool) :
    scan (fun _ => false) b xs = (b,xs.map fun x => (x,b)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [scan,Bool.xor_false,ih,map_cons]

/-- Each cell sees the parity before its own flag contributes. -/
def thin (f : α → Bool) (g : α → Bool → β) (xs : List α) :=
  (scan f false xs).2.map (fun y => g y.1 y.2)

theorem thin_count (f : α → Bool) (g : α → Bool → α) (want : Bool)
    (h : ∀ x b, f (g x b) = keep want b (f x)) (xs : List α) :
    marks f (thin f g xs) = (marks f xs + (!want).toNat)/2 := by
  suffices ∀ b, marks f ((scan f b xs).2.map fun y => g y.1 y.2) =
      (marks f xs + (b == want).toNat)/2 by
    cases want <;> exact this false
  induction xs with
  | nil => intro b; cases b <;> cases want <;> simp [marks,scan]
  | cons x xs ih =>
    intro b
    rw [scan]
    dsimp only
    rw [map_cons,marks_cons,marks_cons,ih,h]
    cases b <;> cases want <;> cases f x <;> simp [keep] <;> omega

theorem thin_size (f : α → Bool) (g : α → Bool → β) (xs : List α) :
    (thin f g xs).length = xs.length := by simp [thin,scan_size]

theorem thin_preserve {γ : Type} (f : α → Bool) (g : α → Bool → α) (u : α → γ)
    (h : ∀ x b, u (g x b) = u x) (xs : List α) : (thin f g xs).map u = xs.map u := by
  simp only [thin,map_map,Function.comp_def,h]
  exact scan_map_left f false xs u

def choose (xs : List Record) := thin Record.pick chooseOne xs

def shrink (xs : List Record) := thin Record.size countOne xs

def half (xs : List Bool) := thin id (fun x b => keep false b x) xs

theorem choose_marks (xs : List Record) :
    marks Record.pick (choose xs) = (marks Record.pick xs + 1)/2 :=
  thin_count _ _ false (fun _ _ => rfl) xs

theorem shrink_marks (xs : List Record) :
    marks Record.size (shrink xs) = marks Record.size xs / 2 :=
  thin_count _ _ true (fun _ _ => rfl) xs

theorem half_marks (xs : List Bool) :
    marks id (half xs) = (marks id xs+1)/2 :=
  thin_count _ _ false (fun _ _ => rfl) xs

theorem shrink_choose_size (xs : List Record) : (shrink (choose xs)).length = xs.length := by
  rw [shrink,choose,thin_size,thin_size]

theorem half_size (xs : List Bool) : (half xs).length = xs.length := thin_size _ _ _

end UTMs.Binary14.Poly

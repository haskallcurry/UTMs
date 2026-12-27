module

public import UTMs.Binary14.Words

/-!
# The word instruction interpreter

A program of price 2^z uses blocks of length 2^(z+2), hence exactly
2^(2z+2) A and D commands. The time and gap counters grow independently
of the word instruction currently being interpreted.
-/

@[expose] public section

namespace UTMs.Binary14.Words

open List StateTransition

def half (z : ℕ) := 2^(z+1)
def depth (z : ℕ) := z + (z+2)

theorem half_gt (z : ℕ) : 2^z < half z := by
  rw [half, Nat.pow_succ]
  have := Nat.pow_pos (by decide : 0 < 2) (n := z)
  omega

theorem program_size {z : ℕ} {p : Program} (hp : price p = 2^z) :
    (commands (half z) p).length = 2^(depth z) := by
  rw [commands_length p (hp ▸ half_gt z : price p < half z), hp, depth, Nat.pow_add,
    half, Nat.pow_succ 2 (z+1), Nat.mul_two]

def layout (z t g : ℕ) (p : Program) (xs : Word) : Config :=
  running (depth z) t g (commands (half z) p) (data (half z) xs)

/-- Start in L at the program delimiter, with a gap of two ones. -/
def init (z : ℕ) (p : Program) (xs : Word) := layout z 0 0 p xs

def Represents (z : ℕ) (c : Cfg) (s : Config) : Prop :=
  price c.program = 2^z ∧ ∃ t g, s = layout z t g c.program c.data

theorem price_ne_nil {z : ℕ} {p : Program} (h : price p = 2^z) : p ≠ [] := by
  rintro rfl
  exact (Nat.pow_pos (by decide : 0 < 2) (n := z)).ne h

theorem simulate (z : ℕ) : Simulates tick step (Represents z) where
  step := by
    rintro ⟨p, xs⟩ _ s ⟨hp, t, g, rfl⟩ hs
    change price p = 2^z at hp
    obtain ⟨w, ps, rfl⟩ := exists_cons_of_ne_nil (price_ne_nil hp)
    cases xs with
    | nil => cases hs
    | cons b xs =>
      cases hs
      have hw : w.length < half z := by rw [price_cons] at hp; have := half_gt z; omega
      refine ⟨_, ⟨?_, t + (site (half z) w).length, g + (block (half z) b).length, rfl⟩, ?_⟩
      · change price (ps ++ [w]) = 2^z
        rw [price_cons] at hp
        rw [price_append, price_cons, price_nil]; omega
      · have hb : block (half z) b ≠ [] := by
          intro h
          have hl := congrArg List.length h
          simp [block, pair, half] at hl
          have := Nat.pow_pos (by decide : 0 < 2) (n := z+1)
          omega
        have h := (site_chunk b w hw.le).run (commands (half z) ps) (data (half z) xs)
          (program_size hp) (valid_data _ (b :: xs)) t g hb
        simpa only [layout, commands, flatMap_cons, flatMap_append, flatMap_nil, append_nil,
          data_cons, data_append] using! h
  stop := by
    rintro ⟨p, xs⟩ _ ⟨hp, t, g, rfl⟩ hs
    change price p = 2^z at hp
    obtain ⟨w, ps, rfl⟩ := exists_cons_of_ne_nil (price_ne_nil hp)
    cases xs with
    | cons => cases hs
    | nil =>
      have hw : w.length < half z := by rw [price_cons] at hp; have := half_gt z; omega
      obtain ⟨u, hu⟩ := first_pop hw
      have h := program_size hp
      change Halts step (running (depth z) t g (commands (half z) (w :: ps)) [])
      rw [commands, flatMap_cons, hu, cons_append] at h ⊢
      exact end_run h t g

theorem interpreter_correct {z : ℕ} {p : Program} (hp : price p = 2^z) (xs : Word) :
    Halts machine.step (init z p xs) ↔ Halts tick ⟨p, xs⟩ :=
  (simulate z).halts_iff ⟨hp, 0, 0, rfl⟩

end UTMs.Binary14.Words

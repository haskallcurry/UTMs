module

public import UTMs.Genera.Production

/-!
# Composing blocks and tracking alignment

`Converts` summarizes the output and final program counter of a queue
prefix. Counters are absolute numbers but compared modulo the program length.
-/

@[expose] public section

namespace UTMs.Genera.Grammar

open List Grill StateTransition

variable {α : Type} [DecidableEq α] (G : Grammar α)

def config (i : ℕ) (xs : List Bool) : Grill.Config := ⟨G.program.rotate i, xs⟩

structure Converts (i : ℕ) (xs ys : List Bool) (j : ℕ) : Prop where
  out : emit G.run i xs = ys
  pos : i + xs.length ≡ j [MOD 14*G.a]

theorem emit_congr {i j : ℕ} (h : i ≡ j [MOD 14*G.a]) (xs : List Bool) :
    emit G.run i xs = emit G.run j xs := by
  induction xs generalizing i j with
  | nil => rfl
  | cons b bs ih => rw [emit, emit, G.run_congr h, ih (h.add_right 1)]

theorem rotate_congr {i j : ℕ} (h : i ≡ j [MOD 14*G.a]) :
    G.program.rotate i = G.program.rotate j := by
  rw [← rotate_mod, ← rotate_mod G.program j, length_program,
    show i % (14*G.a) = j % (14*G.a) from h]

namespace Converts

variable {G} {i j k : ℕ} {u v w x : List Bool}

theorem nil : G.Converts i [] [] i := ⟨rfl, .refl _⟩

theorem append (hu : G.Converts i u v j) (hw : G.Converts j w x k) :
    G.Converts i (u ++ w) (v ++ x) k where
  out := by rw [emit_append, hu.out, G.emit_congr hu.pos, hw.out]
  pos := by
    rw [length_append, ← Nat.add_assoc]
    exact (hu.pos.add_right _).trans hw.pos

theorem process (h : G.Converts i u v j) (rest : List Bool) :
    Reaches Grill.step (G.config i (u ++ rest)) (G.config j (rest ++ v)) := by
  have he := G.realizes.process i u rest
  rw [h.out, G.rotate_congr h.pos] at he
  exact he

theorem process_all (h : G.Converts i u v j) :
    Reaches Grill.step (G.config i u) (G.config j v) := by
  simpa only [append_nil, nil_append] using h.process []

theorem process_all₁ (h : G.Converts i u v j) (hu : u ≠ []) :
    Reaches₁ Grill.step (G.config i u) (G.config j v) := by
  have he := G.realizes.process₁ i u [] hu
  rw [h.out, G.rotate_congr h.pos, append_nil, nil_append] at he
  exact he

end Converts

private theorem mod_period {i j m : ℕ} (h : i = j ∨ i = j+m ∨ i = j+m+m) : i ≡ j [MOD m] := by
  rcases h with rfl | rfl | rfl <;> simp [Nat.ModEq, Nat.add_mod_right]

/-- An ordinary parent advances by half a period exactly when its width is one. -/
theorem E_alignment (p : Bool) (s : ℕ) {y : α} (hy : y ≠ G.stop) :
    G.base p + s + (G.E y).length ≡ G.base (p ^^ G.width y) + s [MOD 14*G.a] := by
  rw [length_E, z, ite_eq_right hy]
  cases p <;> cases G.width y <;> simp only [base, Bool.false_eq_true, ↓reduceIte,
    Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true] <;> apply mod_period <;> omega

/-- Each ordinary reverse block toggles phase, so a pair preserves phase. -/
theorem D_alignment (p side : Bool) (s : ℕ) {y : α} (hy : y ≠ G.stop) :
    G.base p + s + (G.D side y).length ≡ G.base (!p) + s [MOD 14*G.a] := by
  rw [length_D, z, ite_eq_right hy]
  cases p <;> cases G.width y <;> simp only [base, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.not_true] <;> apply mod_period <;> omega

theorem stop_alignment (p side : Bool) :
    G.base p + (G.D side G.stop).length ≡ G.base (!p) + 3*G.a [MOD 14*G.a] := by
  have := G.a_even
  rw [length_D, z, ite_eq_left rfl]
  cases p <;> simp only [base, Bool.false_eq_true, ↓reduceIte,
    Bool.not_false, Bool.not_true] <;> apply mod_period <;> omega

theorem E_converts (p : Bool) {y : α} (hy : y ≠ G.stop) :
    G.Converts (G.base p) (G.E y)
      (G.D false (G.children p y).1 ++ G.D true (G.children p y).2)
      (G.base (p ^^ G.width y)) :=
  ⟨G.emit_E p y, G.E_alignment p 0 hy⟩

theorem D_converts (p side : Bool) {y : α} (hy : y ≠ G.stop) :
    G.Converts (G.base p) (G.D side y) (G.E y) (G.base (!p)) :=
  ⟨G.emit_D p side y, G.D_alignment p side 0 hy⟩

theorem stop_converts (p side : Bool) :
    G.Converts (G.base p) (G.D side G.stop) (G.E G.stop) (G.base (!p) + 3*G.a) :=
  ⟨G.emit_D p side G.stop, G.stop_alignment p side⟩

end UTMs.Genera.Grammar

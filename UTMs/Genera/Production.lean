module

public import UTMs.Genera.Program

/-!
# Single-block production identities

At normal alignment a forward block produces two reverse blocks, which
individually reproduce the forward blocks of their symbols. At displacement
`3a` every one in either kind of block emits just one zero.
-/

@[expose] public section

namespace UTMs.Genera.Grammar

open List Grill

variable {α : Type} [DecidableEq α] (G : Grammar α)

theorem E_output (p : Bool) (s : ℕ) (hs : s % 2 = 0) (y : α) :
    emit G.run (G.base p+s) (G.E y) =
      zeros (G.a-3) ++ bandOutput G.run (G.base p+s+G.Epos y) 7 ++ zeros (G.a-4) := by
  have := G.a_ge
  have := G.base_even p
  rw [E, emit_triple _ _ _ _ _ _ _ G.run_even (by omega) (by unfold u; omega)]
  rw [show G.base p+s+G.u y+2*(G.a-3)+2 = G.base p+s+G.Epos y by unfold u Epos; omega]

theorem D_output (p : Bool) (s : ℕ) (hs : s % 2 = 0) (side : Bool) (y : α) :
    emit G.run (G.base p+s) (G.D side y) =
      zeros (G.u y) ++ bandOutput G.run (G.base p+s+G.Dpos side y) 3 ++
        zeros (G.v y + G.z y) := by
  have := G.a_ge
  have := G.a_even
  have := G.base_even p
  rw [D, emit_triple _ _ _ _ _ _ _ G.run_even (by omega) (by split <;> omega)]
  rw [show G.base p+s+(if side then 1 else G.a-3)+2*G.u y+2 =
    G.base p+s+G.Dpos side y by unfold u Dpos; split <;> omega]

theorem emit_E (p : Bool) (y : α) :
    emit G.run (G.base p) (G.E y) =
      G.D false (G.children p y).1 ++ G.D true (G.children p y).2 := by
  have h : bandOutput G.run (G.base p+G.Epos y) 7 = bandOutput (G.forwardBand p y) 0 7 :=
    bandOutput_congr (fun t ht => by rw [Nat.zero_add]; exact G.run_E p y t ht)
  refine (G.E_output p 0 rfl y).trans ?_
  rw [Nat.add_zero, h]
  simp [bandOutput, forwardBand, D, triple, zeros, append_assoc, grill]

theorem emit_D (p side : Bool) (y : α) :
    emit G.run (G.base p) (G.D side y) = G.E y := by
  have h : bandOutput G.run (G.base p+G.Dpos side y) 3 = bandOutput (reverseBand G.a) 0 3 :=
    bandOutput_congr (fun t ht => by rw [Nat.zero_add]; exact G.run_D p side y t ht)
  refine (G.D_output p 0 rfl side y).trans ?_
  rw [Nat.add_zero, h]
  simp [bandOutput, reverseBand, E, triple, append_assoc]

theorem emit_E_shifted (p : Bool) (y : α) :
    ∃ n, emit G.run (G.base p + 3*G.a) (G.E y) = zeros n := by
  have := G.a_even
  rw [G.E_output p _ (by omega), bandOutput_zeros, zeros_append, zeros_append]
  · exact ⟨_, rfl⟩
  · intro t ht
    rw [Nat.add_assoc]
    exact G.run_shifted p _ (G.Epos_lt y t ht)

theorem emit_D_shifted (p side : Bool) (y : α) :
    ∃ n, emit G.run (G.base p + 3*G.a) (G.D side y) = zeros n := by
  have := G.a_even
  rw [G.D_output p _ (by omega), bandOutput_zeros, zeros_append, zeros_append]
  · exact ⟨_, rfl⟩
  · intro t ht
    rw [Nat.add_assoc]
    exact G.run_shifted p _ (by have := G.Dpos_lt side y t ht; omega)

end UTMs.Genera.Grammar

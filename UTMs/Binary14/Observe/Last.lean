module

public import UTMs.Binary14.Observe.Progress

/-!
# No spurious next observation during halt cleanup

After all full packets have been processed, the partial packet takes at
most one program cycle. The final failed pop executes D0 once. This
falls short of the count required for another simulated source step.
-/

@[expose] public section

namespace UTMs.Binary14.Watch

open State StateTransition Words Result Counter

theorem none_of_le {m n : ℕ} {a : Config} (h : watch m a = Part.none) (hl : m ≤ n) :
    watch n a = Part.none := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [watch_add, h, Part.bind_none]

theorem Span.skip {m n : ℕ} {a b : Config} {u : List Bool}
    (h : Span m a b u) (hn : 0 < n) :
    watch (m+n) a = watch n b := by
  obtain ⟨_, x, hx, _, hr⟩ := h
  rw [watch_add, Part.eq_some_iff.mpr hx, Part.bind_some, advance hr hn]

theorem next_eq {a b : Config} (h : Reaches quiet a b) (hb : quiet b = none) :
    next a = Part.ofOption (step b) := by
  have he : b ∈ eval quiet a := mem_eval.mpr ⟨h, hb⟩
  rw [next, nextFor, Part.eq_some_iff.mpr he, Part.bind_some]

theorem last_pop (g : ℕ) (l : List Bool) :
    watch 2 (fwd D l (queue g [])) = Part.none := by
  induction g generalizing l with
  | succ g ih =>
    rw [queue_succ, advance (b := fwd D (true :: l) (queue g [])) (.single rfl) (by decide)]
    exact ih _
  | zero =>
    let x := fwd F (true :: l) [false]
    have h₁ : next (fwd D l (queue 0 [])) = Part.some x := next_eq .refl rfl
    have h₂ : next x = Part.none :=
      next_eq (b := fwd C (false :: true :: l) []) (.single rfl) rfl
    rw [watch_succ, h₁, Part.bind_some, watch_succ, h₂, Part.bind_none]

theorem no_data {p : Program} {z : ℕ} (hp : price p = 2^z) (t g : ℕ) :
    watch 2 (layout z t g p []) = Part.none := by
  obtain ⟨w, ps, rfl⟩ := List.exists_cons_of_ne_nil (price_ne_nil hp)
  have hw : w.length < half z := by rw [price_cons] at hp; have := half_gt z; omega
  obtain ⟨u, hu⟩ := first_pop hw
  have h := program_size hp
  change watch 2 (running (depth z) t g (commands (half z) (w :: ps)) []) = _
  rw [commands, List.flatMap_cons, hu, List.cons_append] at h ⊢
  rw [running, advance (next_command_quiet (depth z) t true _ _ h).to_reflTransGen (by decide)]
  exact last_pop _ _

theorem after_pad {z : ℕ} {r : Program} {xs : Word} (hp : price (pad xs.length ++ r) = 2^z)
    (t g : ℕ) : watch (2^depth z + 2) (layout z t g (pad xs.length ++ r) xs) = Part.none := by
  have he : price (r ++ pad xs.length) = 2^z := by
    rwa [price_append, Nat.add_comm, ← price_append]
  by_cases hx : xs = []
  · subst xs; exact none_of_le (no_data hp t g) (Nat.le_add_left _ _)
  obtain ⟨u, h⟩ := sweep_span (read_pad xs) hp t g [] hx
  rw [List.append_nil, List.append_nil] at h
  have hw := program_size hp
  rw [commands, List.flatMap_append, List.length_append] at hw
  apply none_of_le (m := (commands (half z) (pad xs.length)).length + 2)
  · rw [h.skip (by decide), no_data he]
  · unfold commands; omega

theorem no_packets {α : Type} [DecidableEq α] {T : Table α} {n : ℕ} {s : Config}
    (h : T.Timed n ⟨17, []⟩ s) : watch (2^depth T.costExp + 2) s = Part.none := by
  obtain ⟨_, _, v, t, hu, hv, rfl⟩ := h
  change v.length = 17*T.unitSize at hv
  change T.Packed [] _ at hu
  cases hu
  have he : v.length ≤ T.before := by
    rw [hv, Table.unitSize, Table.before, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have hp : pad T.before = pad v.length ++ pad (T.before-v.length) := by
    rw [pad, pad, pad, List.replicate_append_replicate, Nat.add_sub_of_le he]
  have hw := T.program_cost
  rw [Table.program, hp, List.append_assoc, List.append_assoc] at hw ⊢
  exact after_pad hw _ _

theorem before_next {Q : Type} [DecidableEq Q] {M : Binary.Machine Q}
    {c : Binary.Config Q} {es : Entries Q} {s : Config} {n : ℕ}
    (hs : Ready c es) (ht : (target M).Timed n (state c.tape.read es) s)
    (hh : M.step c = none) :
    watch (3472*es.length * 2^depth (target M).costExp) s = Part.none := by
  have hl := size_bound hs
  have hb : answer c < 2*es.length := by
    rw [answer, Binary.number]; have := Bool.toNat_le c.tape.read; omega
  have h := simulate_stop M hs (Option.map_eq_none_iff.mp hh)
  obtain ⟨u, hu, hr⟩ := ht.span_many (by omega) h
  let k := 1216*es.length + answer c
  let C := 2^depth (target M).costExp
  have hp : 0 < C := Nat.two_pow_pos _
  apply none_of_le (m := k*C + (C+2))
  · rw [hr.skip (by omega), no_packets hu]
  · apply Nat.le_trans _ (Nat.mul_le_mul_right C (show k+3 ≤ 3472*es.length by unfold k; omega))
    rw [Nat.add_mul k 3]
    omega

end UTMs.Binary14.Watch

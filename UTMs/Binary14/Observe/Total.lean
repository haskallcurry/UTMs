module

public import UTMs.Binary14.Observe.Explicit

/-!
# Exact count of D0 events up to a halt

A complete packet uses 32 times the scale of a counter unit. At the
end, 17 units of padding each take one D0 per physical bit, and one
more D0 attempts a deletion from the empty queue.
-/

@[expose] public section

namespace UTMs.Binary14.Watch

open State StateTransition Words Result Counter

def Total (f : Config → Option Config) (n : ℕ) (s : Config) : Prop :=
  (monitor f n s).Dom ∧ monitor f (n+1) s = Part.none

theorem Span.total {m n : ℕ} {a b : Config} {u : List Bool}
    (h : Span m a b u) (hn : 0 < n) (ht : Total step n b) : Total step (m+n) a := by
  change (watch (m+n) a).Dom ∧ watch (m+n+1) a = Part.none
  rw [h.skip hn, Nat.add_assoc, h.skip (by omega)]
  exact ht

theorem final_pop (g : ℕ) (l : List Bool) : (watch 1 (fwd D l (queue g []))).Dom := by
  induction g generalizing l with
  | succ g ih =>
    rw [queue_succ, advance (b := fwd D (true :: l) (queue g [])) (.single rfl) (by decide)]
    exact ih _
  | zero =>
    have h : next (fwd D l (queue 0 [])) = Part.some (fwd F (true :: l) [false]) :=
      next_eq .refl rfl
    rw [watch_succ, h, Part.bind_some]
    trivial

theorem empty_total {p : Program} {z : ℕ} (hp : price p = 2^z) (t g : ℕ) :
    Total step 1 (layout z t g p []) := by
  refine ⟨?_, no_data hp t g⟩
  obtain ⟨w, ps, rfl⟩ := List.exists_cons_of_ne_nil (price_ne_nil hp)
  have hw : w.length < half z := by rw [price_cons] at hp; have := half_gt z; omega
  obtain ⟨u, hu⟩ := first_pop hw
  have h := program_size hp
  change (watch 1 (running (depth z) t g (commands (half z) (w :: ps)) [])).Dom
  rw [commands, List.flatMap_cons, hu, List.cons_append] at h ⊢
  rw [running, advance (next_command_quiet (depth z) t true _ _ h).to_reflTransGen (by decide)]
  exact final_pop _ _

theorem pad_total {z : ℕ} {r : Program} {xs : Word} (hp : price (pad xs.length ++ r) = 2^z)
    (t g : ℕ) : Total step (half z * 2 * xs.length + 1)
      (layout z t g (pad xs.length ++ r) xs) := by
  have he : price (r ++ pad xs.length) = 2^z := by
    rwa [price_append, Nat.add_comm, ← price_append]
  by_cases hx : xs = []
  · subst xs
    rw [List.length_nil, Nat.mul_zero]
    exact empty_total hp t g
  obtain ⟨u, h⟩ := sweep_span (read_pad xs) hp t g [] hx
  rw [List.append_nil, List.append_nil] at h
  have hl : price (pad xs.length) < half z := by
    rw [price_append] at hp; have := half_gt z; omega
  have hd : price (pad xs.length) = xs.length := by simp [price, pad]
  rw [commands_length _ hl, hd, ← Nat.mul_two, Nat.mul_comm xs.length] at h
  exact h.total (by decide) (empty_total he _ _)

variable {α : Type} [DecidableEq α] {T : Table α} {n : ℕ} {s : Config}

theorem residual_total (h : T.Timed n ⟨17, []⟩ s) :
    Total step (17*2^T.scale+1) s := by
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
  have h := pad_total hw t (T.cells*n)
  have ht : half T.costExp * 2 * v.length = 17*2^T.scale := by
    rw [hv, Nat.mul_left_comm, T.scale_eq]
  rw [ht] at h
  exact h

omit [DecidableEq α] in
theorem period_scale (S : Table α) : 2^depth S.costExp = 32 * 2^S.scale := by
  have he : depth S.costExp = 5 + S.scale := by
    unfold depth Table.scale Table.costExp
    omega
  rw [he, Nat.pow_add]

theorem packet_total {k : ℕ} {c : Counter.Cfg α} (h : T.Timed n c s)
    (hr : runFor T.tick k c = some ⟨17, []⟩) :
    Total step ((32*k+17)*2^T.scale + 1) s := by
  cases k with
  | zero => cases hr; exact residual_total h
  | succ k =>
    obtain ⟨u, hu, hs⟩ := h.span_many (by omega) hr
    have ht := hs.total (by omega) (residual_total hu)
    rw [period_scale, ← Nat.mul_assoc, Nat.mul_comm (k+1), ← Nat.add_assoc, ← Nat.add_mul] at ht
    exact ht

theorem input_total {k : ℕ} {c : Counter.Cfg α} (hq : c.pos < 18)
    (hr : runFor T.tick k c = some ⟨17, []⟩) (offset : ℕ)
    {r : State} (h : r = C ∨ r = L ∨ r = M) :
    Total (variant r).step ((32*k+17)*2^T.scale + 1)
      (Binary.input L (Encoding.word T offset c)) := by
  have hn := packet_total (Encoding.timed T offset c hq) hr
  rw [Total, Variant.monitor_input h, Variant.monitor_input h, Observe.first_event _ _ _ (by omega),
    Observe.first_event _ _ _ (by omega)]
  exact hn

end UTMs.Binary14.Watch

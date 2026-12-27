module

public import UTMs.Binary14.Result.Readout
public import UTMs.Binary14.Size

/-!
# Counting the cells consumed by the word interpreter

Every word site consumes one encoded bit, whatever it prints. One pass
through a packet therefore adds exactly the same number of ones to the
gap on every branch.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open StateTransition List Words

theorem chunks {p : Program} {u v : Word} {n : ℕ} (h : Reads p u v) (hp : price p < n) :
    Chunk (commands n p) (data n u) (data n v) := by
  induction h with
  | nil => exact .nil
  | @cons p u v w b _ ih =>
    rw [price_cons] at hp
    rw [commands, flatMap_cons, data_cons, data_append]
    exact (site_chunk b w (by omega)).append (ih (by omega))

theorem sweep_span {p r : Program} {u v : Word} {z : ℕ} (h : Reads p u v)
    (hp : price (p ++ r) = 2^z) (t g : ℕ) (xs : Word) (hu : u ≠ []) :
    ∃ t', Watch.Span (commands (half z) p).length (layout z t g (p ++ r) (u ++ xs))
      (layout z t' (g + (half z * 2)*u.length) (r ++ p) (xs ++ v))
      (data (half z) (xs ++ v) ++ [false]) := by
  have hw := program_size hp
  have hlt : price p < half z := by
    rw [price_append] at hp
    have := half_gt z
    omega
  have hn : data (half z) u ≠ [] := by
    intro he
    have he' := congrArg List.length he
    rw [data_length, length_nil] at he'
    exact (Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (by decide)) (length_pos_iff.mpr hu)).ne' he'
  have hv := valid_data (half z) (u ++ xs)
  rw [data_append] at hv
  rw [commands, flatMap_append] at hw
  have hs := (chunks h hlt).run_span (commands (half z) r) (data (half z) xs) hw hv t g hn
  rw [data_length] at hs
  refine ⟨t + (commands (half z) p).length, ?_⟩
  simpa only [layout, commands, flatMap_append, data_append] using! hs

theorem sweep {p r : Program} {u v : Word} {z : ℕ} (h : Reads p u v)
    (hp : price (p ++ r) = 2^z) (t g : ℕ) (xs : Word) :
    ∃ t', Reaches step (layout z t g (p ++ r) (u ++ xs))
      (layout z t' (g + (half z * 2)*u.length) (r ++ p) (xs ++ v)) := by
  by_cases hu : u = []
  · subst u; cases h
    simp only [nil_append, append_nil, length_nil, Nat.mul_zero, Nat.add_zero]
    exact ⟨_, .refl⟩
  obtain ⟨t', h'⟩ := sweep_span h hp t g xs hu
  exact ⟨t', h'.forget.to_reflTransGen⟩

/-- Queue data and its trailing blank at a delimiter. -/
def suffix (s : Config) := (s.tape.right.dropWhile id).tail

theorem suffix_queue (g : ℕ) (u : Word) :
    ((queue g u).dropWhile id).tail = u ++ [false] := by
  induction g with
  | zero => rfl
  | succ g ih => rw [queue_succ, dropWhile_cons_of_pos rfl, ih]

theorem suffix_layout (z t g : ℕ) (p : Program) (xs : Word) :
    suffix (layout z t g p xs) = data (half z) xs ++ [false] :=
  suffix_queue _ _

theorem cycle_span {p : Program} {u v : Word} {z : ℕ} (h : Reads p u v)
    (hp : price p = 2^z) (t g : ℕ) (xs : Word) (hu : u ≠ []) :
    ∃ t', Watch.Span (2^depth z) (layout z t g p (u ++ xs))
      (layout z t' (g + (half z * 2)*u.length) p (xs ++ v))
      (suffix (layout z t' (g + (half z * 2)*u.length) p (xs ++ v))) := by
  simpa only [append_nil, nil_append, suffix_layout, program_size hp] using
    sweep_span h (r := []) (by simpa using hp : price (p ++ []) = 2^z) t g xs hu

theorem read_cycle {p : Program} {u v : Word} {z : ℕ} (h : Reads p u v)
    (hp : price p = 2^z) (t g : ℕ) (xs : Word) :
    ∃ t', Reaches step (layout z t g p (u ++ xs))
      (layout z t' (g + (half z * 2)*u.length) p (xs ++ v)) := by
  simpa only [append_nil, nil_append] using
    sweep h (r := []) (by simpa using hp : price (p ++ []) = 2^z) t g xs

theorem finish {p : Program} {z : ℕ} (hp : price p = 2^z) (t g : ℕ) :
    ∃ c ∈ eval step (layout z t g p []), gap c.tape = g+3 := by
  obtain ⟨w, ps, rfl⟩ := exists_cons_of_ne_nil (price_ne_nil hp)
  have hw : w.length < half z := by rw [price_cons] at hp; have := half_gt z; omega
  obtain ⟨u, hu⟩ := first_pop hw
  have h := program_size hp
  change ∃ c ∈ eval step (running (depth z) t g (commands (half z) (w :: ps)) []), _
  rw [commands, flatMap_cons, hu, cons_append] at h ⊢
  exact empty_run h t g

theorem finish_pad {z : ℕ} {r : Program} {xs : Word} (hp : price (pad xs.length ++ r) = 2^z)
    (t g : ℕ) :
    ∃ c ∈ eval step (layout z t g (pad xs.length ++ r) xs),
      gap c.tape = g + (half z * 2)*xs.length + 3 := by
  obtain ⟨t', h⟩ := sweep (read_pad xs) hp t g []
  rw [append_nil, append_nil] at h
  rw [reaches_eval h]
  apply finish
  rwa [price_append, Nat.add_comm, ← price_append]

end UTMs.Binary14.Result

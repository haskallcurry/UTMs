module

public import UTMs.Binary14.Result.Universal

/-!
# Reading a word queue from a physical tape

Strip the leading gap and marker, then ignore all trailing blanks.
The first bit of each fixed-size block identifies its encoded bit.
-/

@[expose] public section

namespace UTMs.Binary14.Observe

open List Words

/-- Complete consecutive blocks. Ignore any incomplete final block. -/
def chunks (k : ℕ) (xs : Word) :=
  (range (xs.length / k)).map (fun i => (xs.drop (k*i)).take k)

theorem chunks_short {xs : Word} {k : ℕ} (h : xs.length < k) : chunks k xs = [] := by
  rw [chunks, Nat.div_eq_of_lt h]; rfl

theorem chunks_cons {k : ℕ} {u : Word} (hl : u.length = k) (hk : 0 < k) (xs : Word) :
    chunks k (u ++ xs) = u :: chunks k xs := by
  subst k
  rw [chunks, length_append, Nat.add_div_left _ hk, range_succ_eq_map, map_cons, Nat.mul_zero,
    drop_zero, take_left, map_map, chunks]
  simp only [Function.comp_def, Nat.mul_succ, Nat.add_comm (_ * _), ← drop_drop, drop_left]

def trim (xs : Word) := (xs.reverse.dropWhile (!·)).reverse

theorem trim_blanks (xs : Word) (k : ℕ) : trim (xs ++ replicate k false) = trim xs := by
  induction k with
  | zero => rw [replicate_zero, append_nil]
  | succ k ih =>
    rw [replicate_succ', ← append_assoc, trim, reverse_append, reverse_singleton,
      singleton_append, dropWhile_cons_of_pos rfl]
    exact ih

theorem trim_valid {xs : Word} (h : Valid xs) : trim xs = xs := by
  have he : xs = [] ∨ ∃ u, xs = u ++ [true] := by
    induction h with
    | nil => exact .inl rfl
    | one _ ih =>
      rcases ih with rfl | ⟨u, rfl⟩
      · exact .inr ⟨[], rfl⟩
      · exact .inr ⟨true :: u, rfl⟩
    | pair _ ih =>
      rcases ih with rfl | ⟨u, rfl⟩
      · exact .inr ⟨[false], rfl⟩
      · exact .inr ⟨false :: true :: u, rfl⟩
  rcases he with rfl | ⟨u, rfl⟩
  · rfl
  · simp [trim]

def bits (r : Word) := trim (r.dropWhile id).tail

theorem bits_queue {xs : Word} (h : Valid xs) (g k : ℕ) :
    bits (queue g xs ++ replicate k false) = xs := by
  induction g with
  | zero =>
    change trim ((xs ++ [false]) ++ replicate k false) = xs
    rw [trim_blanks]
    exact (trim_blanks xs 1).trans (trim_valid h)
  | succ g ih =>
    rw [queue_succ, cons_append, bits, dropWhile_cons_of_pos rfl]
    exact ih

def unpack (n : ℕ) (xs : Word) :=
  (chunks (n*2) xs).map fun w => !w.headD false

theorem unpack_data {n : ℕ} (hp : 0 < n) (xs : Word) : unpack n (data n xs) = xs := by
  induction xs with
  | nil => simp [unpack, data, chunks]
  | cons b xs ih =>
    have hl : (Words.block n b).length = n*2 := by rw [Words.block, length_copies]; rfl
    rw [unpack, data_cons, chunks_cons hl (by omega), map_cons, ← unpack, ih]
    cases n with
    | zero => omega
    | succ n => rw [Words.block, copies_succ]; cases b <;> rfl

end UTMs.Binary14.Observe

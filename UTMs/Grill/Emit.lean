module

public import UTMs.Grill.Basic
public import Mathlib.Data.Nat.ModEq

/-!
# Processing a finite queue prefix

For proofs about long blocks it is convenient to know the run at an absolute
index. We connect a periodic function of the index to the finite rotating
program of `Grill.step`, keeping the untouched queue suffix explicit.
-/

@[expose] public section

namespace UTMs.Grill

open List StateTransition

def zeros (n : ℕ) : List Bool := replicate n false

@[simp] theorem length_zeros (n : ℕ) : (zeros n).length = n := length_replicate

theorem zeros_append (m n : ℕ) : zeros m ++ zeros n = zeros (m+n) :=
  (replicate_add m n false).symm

/-- Concatenation of all outputs produced by a prefix. -/
def emit (f : ℕ → ℕ) : ℕ → List Bool → List Bool
  | _, [] => []
  | i, b :: bs => (if b then grill (f i) else []) ++ emit f (i+1) bs

theorem emit_append (f : ℕ → ℕ) (i : ℕ) (xs ys : List Bool) :
    emit f i (xs ++ ys) = emit f i xs ++ emit f (i + xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [emit]
  | cons b bs ih =>
    rw [cons_append, emit, ih, emit, append_assoc, length_cons]
    rw [show i+1+bs.length = i+(bs.length+1) by omega]

@[simp] theorem emit_zeros (f : ℕ → ℕ) (i n : ℕ) : emit f i (zeros n) = [] := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => exact ih (i+1)

/-- The `k` ones in a grill occur at offsets `1,3,...,2k-1`. -/
def bandOutput (f : ℕ → ℕ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | i, k+1 => grill (f i) ++ bandOutput f (i+2) k

theorem emit_grill (f : ℕ → ℕ) (i k : ℕ) :
    emit f i (grill k) = bandOutput f (i+1) k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => exact congrArg (grill (f (i+1)) ++ ·) (ih (i+2))

theorem bandOutput_congr {f g : ℕ → ℕ} {i j k : ℕ}
    (h : ∀ t, t < k → f (i+2*t) = g (j+2*t)) :
    bandOutput f i k = bandOutput g j k := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    rw [bandOutput, bandOutput, show f i = g j from h 0 (Nat.succ_pos _)]
    congr 1
    apply ih
    intro t ht
    rw [show i+2+2*t = i+2*(t+1) by omega, show j+2+2*t = j+2*(t+1) by omega]
    exact h (t+1) (by omega)

theorem bandOutput_zeros {f : ℕ → ℕ} {i k : ℕ}
    (h : ∀ t, t < k → f (i+2*t) = 0) : bandOutput f i k = zeros k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [bandOutput, show f i = 0 from h 0 (Nat.succ_pos _)]
    change false :: bandOutput f (i+2) k = false :: zeros k
    congr 1
    apply ih
    intro t ht
    rw [show i+2+2*t = i+2*(t+1) by omega]
    exact h (t+1) (by omega)

theorem halt_zeros (p : List ℕ) (n : ℕ) : Halts step ⟨p, zeros n⟩ := by
  induction n generalizing p with
  | zero => cases p <;> exact halts_now rfl
  | succ n ih =>
    cases p with
    | nil => exact halts_now rfl
    | cons k ks =>
      apply halts_of_reaches (b := ⟨ks ++ [k], zeros n⟩) _ (ih _)
      exact .single (by simp [step, zeros, replicate_succ])

/-- A finite realization of a run function. -/
structure Realizes (p : List ℕ) (f : ℕ → ℕ) : Prop where
  head : ∀ i, (p.rotate i).head? = some (f i)

variable {p : List ℕ} {f : ℕ → ℕ}

theorem realizes_range (N : ℕ) (hN : 0 < N) (f : ℕ → ℕ) (hf : ∀ i, f (i % N) = f i) :
    Realizes ((range N).map f) f where
  head i := by
    have hl : 0 < ((range N).map f).length := by simpa
    rw [head?_eq_getElem?, getElem?_rotate hl, length_map, length_range, Nat.zero_add,
      getElem?_map, getElem?_range (Nat.mod_lt i hN)]
    simp [hf]

theorem Realizes.single (h : Realizes p f) (i : ℕ) (b : Bool) (ys : List Bool) :
    step ⟨p.rotate i, b :: ys⟩ =
      some ⟨p.rotate (i+1), ys ++ if b then grill (f i) else []⟩ := by
  obtain ⟨ks, he⟩ := head?_eq_some_iff.mp (h.head i)
  rw [← rotate_rotate, he]
  simp [step]

theorem Realizes.process (h : Realizes p f) (i : ℕ) (xs ys : List Bool) :
    Reaches step ⟨p.rotate i, xs ++ ys⟩
      ⟨p.rotate (i + xs.length), ys ++ emit f i xs⟩ := by
  induction xs generalizing i ys with
  | nil => simp only [length_nil, Nat.add_zero, nil_append, emit, append_nil]; exact .refl
  | cons b bs ih =>
    rw [cons_append, emit, length_cons]
    refine .head (h.single _ _ _) ?_
    rw [append_assoc, ← append_assoc ys, show i+(bs.length+1) = i+1+bs.length by omega]
    exact ih _ _

theorem Realizes.process₁ (h : Realizes p f) (i : ℕ) (xs ys : List Bool) (hn : xs ≠ []) :
    Reaches₁ step ⟨p.rotate i, xs ++ ys⟩
      ⟨p.rotate (i + xs.length), ys ++ emit f i xs⟩ := by
  obtain ⟨b, bs, rfl⟩ := exists_cons_of_ne_nil hn
  rw [cons_append, emit, length_cons]
  refine .head' (h.single _ _ _) ?_
  rw [append_assoc, ← append_assoc ys, show i+(bs.length+1) = i+1+bs.length by omega]
  exact h.process _ _ _

end UTMs.Grill

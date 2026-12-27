module

public import UTMs.Binary14.Runs

/-!
# A cyclic queue with word instructions

A site contains a binary word. With a one at the front it outputs the
word with each one doubled. On a zero it outputs two ones for each letter.
One site is implemented by reading a block of 2n physical bits.
-/

@[expose] public section

namespace UTMs.Binary14.Words

open List StateTransition

abbrev Word := List Bool
abbrev Program := List Word

def atom (x : Bool) : Word := if x then [true, true] else [false]

def emit (b : Bool) (w : Word) : Word := w.flatMap fun x => atom (!b || x)

@[simp] theorem emit_append (b : Bool) (w v : Word) :
    emit b (w ++ v) = emit b w ++ emit b v := flatMap_append

@[simp] theorem emit_nil (b : Bool) : emit b [] = [] := rfl

theorem emit_cons (b c : Bool) (w : Word) :
    emit b (c :: w) = atom (!b || c) ++ emit b w := rfl

structure Cfg where
  program : Program
  data : Word
  deriving DecidableEq, Repr

def tick : Cfg → Option Cfg
  | ⟨w :: p, b :: xs⟩ => some ⟨p ++ [w], xs ++ emit b w⟩
  | _ => none

def price (p : Program) := p.length + p.flatten.length

@[simp] theorem price_append (p q : Program) : price (p ++ q) = price p + price q := by
  simp only [price, length_append, flatten_append]
  omega

@[simp] theorem price_cons (w : Word) (p : Program) :
    price (w :: p) = (w.length+1) + price p := by
  simp only [price, length_cons, flatten_cons, length_append]
  omega

@[simp] theorem price_nil : price [] = 0 := rfl

/-- Each physical pair is 01 for a one, 11 for a zero. -/
def pair (b : Bool) := [!b, true]

def block (n : ℕ) (b : Bool) := copies n (pair b)

def data (n : ℕ) (xs : Word) : Word := xs.flatMap (block n)

theorem data_cons (n : ℕ) (b : Bool) (xs : Word) :
    data n (b :: xs) = block n b ++ data n xs := rfl

@[simp] theorem data_append (n : ℕ) (xs ys : Word) :
    data n (xs ++ ys) = data n xs ++ data n ys := flatMap_append

theorem valid_block (n : ℕ) (b : Bool) : Valid (block n b) := by
  apply Valid.copies
  cases b
  · exact .one (.one .nil)
  · exact .pair .nil

theorem valid_data (n : ℕ) (xs : Word) : Valid (data n xs) := by
  induction xs with
  | nil => exact .nil
  | cons b _ ih => exact (valid_block n b).append ih

theorem output (n : ℕ) (x : Bool) :
    copies (n+n) (unit x) = data n (atom x) := by
  cases x with
  | false =>
    change copies (n+n) [true] = copies n [true, true] ++ []
    rw [append_nil, copies_singleton]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show n+1+(n+1) = n+n+1+1 by omega, replicate_succ, replicate_succ, copies_succ, ← ih]
      rfl
  | true =>
    change copies (n+n) (unit true) = block n true ++ (block n true ++ [])
    rw [append_nil, copies_add]; rfl

def idle : Word := cmds 0 ++ cmds 0

def sample (n : ℕ) (x : Bool) : Word :=
  if x then cmds 0 ++ cmds (n+n) else cmds (n+n) ++ cmds 0

theorem idle_chunk (k : ℕ) (b : Bool) :
    Chunk (copies k idle) (block k b) [] := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [copies_succ, block, copies_succ]
    exact ((Chunk.single 0 (!b)).append (Chunk.single 0 true)).append ih

theorem sample_chunk (n : ℕ) (b x : Bool) :
    Chunk (sample n x) (pair b) (data n (atom (!b || x))) := by
  rw [← output]
  cases x
  · simpa only [copies_zero, append_nil, Bool.or_false] using!
      (Chunk.single (n+n) (!b)).append (Chunk.single 0 true)
  · simpa only [copies_zero, nil_append, Bool.or_true] using!
      (Chunk.single 0 (!b)).append (Chunk.single (n+n) true)

theorem samples (n : ℕ) (b : Bool) (w : Word) :
    Chunk (w.flatMap (sample n)) (block w.length b) (data n (emit b w)) := by
  induction w with
  | nil => exact .nil
  | cons x w ih =>
    rw [flatMap_cons, emit_cons, data_append, length_cons, block, copies_succ]
    exact (sample_chunk n b x).append ih

def site (n : ℕ) (w : Word) : Word :=
  copies (n-w.length) idle ++ w.flatMap (sample n)

theorem site_chunk {n : ℕ} (b : Bool) (w : Word) (h : w.length ≤ n) :
    Chunk (site n w) (block n b) (data n (emit b w)) := by
  have t := (idle_chunk (n-w.length) b).append (samples n b w)
  rw [block, block, ← copies_add, Nat.sub_add_cancel h, nil_append] at t
  exact t

theorem first_pop {n : ℕ} {w : Word} (h : w.length < n) :
    ∃ rest, site n w = true :: rest := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n - w.length ≠ 0 by omega)
  rw [site, hk, copies_succ]
  exact ⟨_, rfl⟩

theorem samples_length (n : ℕ) (w : Word) :
    (w.flatMap (sample n)).length = w.length * (n+n+2) := by
  induction w with
  | nil => simp
  | cons x w ih =>
    rw [flatMap_cons, length_append, ih, length_cons, Nat.succ_mul]
    cases x <;> simp only [sample, cmds, length_append, length_replicate, length_nil,
      length_cons, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem site_length {n : ℕ} (w : Word) (h : w.length ≤ n) :
    (site n w).length = (w.length+1)*(n+n) := by
  rw [site, length_append, length_copies, samples_length, Nat.succ_mul, Nat.mul_add w.length]
  change (n-w.length)*2 + _ = _
  omega

def commands (n : ℕ) (p : Program) : Word := p.flatMap (site n)

theorem commands_length {n : ℕ} (p : Program) (h : price p < n) :
    (commands n p).length = price p * (n+n) := by
  induction p with
  | nil => simp [commands]
  | cons w p ih =>
    rw [price_cons] at h ⊢
    rw [commands, flatMap_cons, length_append, site_length w (by omega), ← commands,
      ih (by omega), Nat.add_mul (w.length+1)]

end UTMs.Binary14.Words

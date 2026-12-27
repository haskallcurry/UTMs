module

public import UTMs.Binary14.Result.Unpadded

/-!
# A source prefix that separates the two parts of the clock

A new source state clears a string of ones and the following zero,
then enters the original source. This forces enough steps even for an
immediate halt, and the initial row has odd length. Both properties hold
for every word, including the empty one.
-/

@[expose] public section

namespace UTMs.Binary14.Result.Repeat

open List StateTransition
open Binary (input number)
open Repetition (embed)

def preamble (xs : List Bool) := replicate (xs.length + 3) true ++ false :: xs

def count (xs : List Bool) := number (preamble xs)

open Primrec in
theorem count_primrec : Primrec count := by
  have ht : Primrec fun n => replicate n true := by
    have hu : Primrec fun n => (range n).map fun _ => true :=
      list_map list_range (const true).to₂
    exact hu.of_eq fun _ => by simp
  exact Binary.number_primrec.comp
    (list_append.comp (ht.comp (nat_add.comp list_length (const 3))) (list_cons.comp (const false) .id))

variable {Q : Type} (M : Binary.Machine Q) (q : Q)

def start (xs : List Bool) : Binary.Config (Option Q) := ⟨none, [], true, preamble xs⟩

theorem size (xs : List Bool) :
    (entries (start (Q := Q) xs)).length = count xs + 2 := by
  simp [entries, start, Binary.middle, Binary.cells, number, count]

theorem odd (xs : List Bool) : (entries (start (Q := Q) xs)).length % 2 = 1 := by
  rw [size, count, preamble, replicate_succ, cons_append, number, Bool.toNat_true]
  omega

theorem log_size (xs : List Bool) :
    (entries (start (Q := Q) xs)).length.log2 + 6 ≤ 2*(xs.length + 5) := by
  have h := BinaryWords.number_lt (preamble xs)
  change count xs < 2^(preamble xs).length at h
  have hl : (preamble xs).length = 2*xs.length + 4 := by simp [preamble]; omega
  have hp : 2 ≤ 2^(preamble xs).length :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ (preamble xs).length by omega)
  have he : (count xs + 2).log2 < (preamble xs).length + 1 := by
    rw [Nat.log2_lt (by omega), Nat.pow_succ]
    omega
  rw [size]
  omega

/-- State none clears the prefix. Every other state has its original action. -/
def strip : Binary.Machine (Option Q) where
  states := (Repetition.enter M q).states
  covers := (Repetition.enter M q).covers
  table
    | none, true => some ⟨false, .right, none⟩
    | none, false => some ⟨false, .right, some q⟩
    | some r, b => (M.table r b).map fun a => ⟨a.write, a.move, some a.next⟩

def padded (xs : List Bool) : Binary.Config Q :=
  ⟨q, Tape.atRight false (replicate (xs.length+5) false) xs⟩

theorem clear (xs : List Bool) (n k : ℕ) :
    runFor (strip M q).step (n+1)
      ⟨none, Tape.atRight false (replicate k false) (replicate n true ++ false :: xs)⟩ =
      some (embed (⟨q, Tape.atRight false (replicate (k+n+1) false) xs⟩ : Binary.Config Q)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [runFor, replicate_succ (n := n)]
    rw [show k + n.succ + 1 = k.succ + n + 1 by omega]
    exact ih k.succ

theorem enter (xs : List Bool) :
    runFor (strip M q).step (xs.length+5) (start xs) = some (embed (padded q xs)) := by
  have he := clear M q xs (xs.length+4) 0
  rw [Nat.zero_add] at he
  exact he

theorem embed_step (c : Binary.Config Q) :
    (strip M q).step (embed c) = (M.step c).map embed := by
  simp only [Binary.Machine.step, Binary.Machine.fetch, strip, embed]
  cases M.table c.state c.tape.read <;> rfl

variable {M} {c d : Binary.Config Q}

theorem embed_run (h : Reaches M.step c d) :
    ∃ n, runFor (strip M q).step n (embed c) = some (embed d) ∧
      d.tape.right.length ≤ c.tape.right.length + n := by
  induction h with
  | refl => exact ⟨0, rfl, Nat.le_refl _⟩
  | @tail b e _ ht ih =>
    obtain ⟨n, hn, hl⟩ := ih
    refine ⟨n+1, ?_, ?_⟩
    · rw [runFor_add, hn, Option.bind_some, runFor, embed_step, ht]
      rfl
    · obtain ⟨⟨w, a, r⟩, _, rfl⟩ := Option.map_eq_some_iff.mp ht
      cases a <;> simp only [Binary.execute, Tape.move, Tape.atLeft, Tape.atRight,
        length_cons, length_tail] <;> omega

variable (M)

theorem embed_halts (c : Binary.Config Q) :
    Halts (strip M q).step (embed c) ↔ Halts M.step c := by
  have h : Simulates M.step (strip M q).step (fun c d => d = embed c) := by
    constructor
    · intro a _ b he hab
      subst_vars
      exact ⟨_, rfl, .single (by rw [embed_step, hab]; rfl)⟩
    · rintro a _ rfl ha
      exact halts_now (by rw [embed_step, ha]; rfl)
  exact h.halts_iff rfl

theorem enter_halts (xs : List Bool) :
    Halts (strip M q).step (start xs) ↔ Halts M.step (padded q xs) := by
  rw [Halts, reaches_eval (reaches_of_runFor (enter M q xs))]
  exact embed_halts M q _

end UTMs.Binary14.Result.Repeat

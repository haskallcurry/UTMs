module

public import UTMs.Binary14.Access.Packets

/-!
# Random access to the full input of the fourteen-state machine

The reader exposes the program, gap, packet row and final phase suffix
as a finite view. Its length and every cell agree with the input word
from the numerical universality theorem.
-/

@[expose] public section

namespace UTMs.Binary14.Access

open List Words Result Counter View

variable {α : Type}

def checkIndex (idx : α → ℕ) : ℕ → List α → Bool
  | _, [] => true
  | i, x :: xs => if idx x = i then checkIndex idx (i+1) xs else false

theorem checked_get {idx : α → ℕ} {a i : ℕ} {xs : List α} {x : α}
    (h : checkIndex idx a xs = true) (hi : xs[i]? = some x) : idx x = a+i := by
  induction xs generalizing a i with
  | nil => simp at hi
  | cons y ys ih =>
    rw [checkIndex] at h
    split at h
    · rename_i he
      cases i with
      | zero => simp at hi; subst y; exact he
      | succ i =>
        rw [getElem?_cons_succ] at hi
        rw [ih h hi]
        omega
    · contradiction

variable [DecidableEq α] (T : Table α)

theorem checked_index (idx : α → ℕ) (h : checkIndex idx 0 T.letters = true) : idx = T.number := by
  funext x
  exact (checked_get h (T.get_number x)).trans (Nat.zero_add _)

/-- Pairing inserts a one before each program bit. Short-circuiting the
even positions avoids an expensive query for a known 1. -/
def paired (v : View Bool) : View Bool :=
  ⟨2*v.size, fun i => i%2 == 0 || v.get (i/2)⟩

theorem paired_exact {v : View Bool} {w : Word} (h : v.Represents w) :
    (paired v).Represents (pairs w) := by
  have he : paired v = v.expand 2 (fun b => literal [true,b]) := by
    unfold paired View.expand
    congr 1
    funext i
    have hu : i%2 = 0 ∨ i%2 = 1 := by omega
    rcases hu with hi|hi <;> rw [hi] <;> rfl
  rw [he]
  exact h.expand (fun b => exact_literal [true,b]) (fun _ => rfl)

def programView (L : Shape) (idx : α → ℕ) : View Bool :=
  paired ⟨2^depth T.costExp, bit L (even L (reader T idx L.r T.letters.toArray))⟩

theorem program_exact :
    (programView T (shape T) T.number).Represents (pairs (Encoding.program T)) := by
  apply paired_exact
  exact ⟨packed_length (program_size T.program_cost), fun _ h => program_read T h⟩

structure Input where
  tape : View Bool
  size : ℕ
  labels : ℕ
  H : ℕ
  program : ℕ
  marker : ℕ
  header : ℕ
  phase : ℕ

def Input.cell (s : Input) (i : ℤ) := if i < 0 then false else s.tape.cell i.toNat

def Input.total (s : Input) := s.tape.size

/-- The gap offset and packet row are independent inputs. This allows
both the padded compiler and the one-block family to use this reader. -/
def fromPackets (idx : α → ℕ) (s n : ℕ) (ps : View α) (q : ℕ) : Input :=
  let L := shape T
  let prog := programView T L idx
  let gap := T.cells * n + 2
  let marker := prog.size + 1 + gap
  let data := payload L idx T.move ps q
  let tape := prog ++ (one false ++ (fill gap true ++ (one false ++ (data ++ one false))))
  let hdr := marker + 1 + (L.before + 16*idx (ps.get 0))*L.H
  let phase := marker + 1 + T.cells*ps.size
  ⟨tape, s, T.letters.length, L.H, prog.size, marker, hdr, phase⟩

theorem fromPackets_exact {xs : List α} {ps : View α} (hp : ps.Represents xs) (s n q : ℕ) :
    (fromPackets T T.number s n ps q).tape.Represents (Encoding.word T n ⟨q,xs⟩) := by
  rw [Encoding.word, queue]
  have hv := payload_exact T hp q
  have hh := (program_exact T).append ((single false).append ((filled (T.cells*n+2) true).append
    ((single false).append (hv.append (single false)))))
  simp only [singleton_append] at hh
  exact hh

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

abbrev Label (Q : Type) := Result.Item (Binary.Letter Q)

def assemble (idx : Label Q → ℕ) : Input :=
  let s := (letters c).size
  fromPackets (target M) idx s (496*s) (packets c) (Expansion.phase c.tape.read)

/-- Use a fast label index if it agrees with the enumeration, falling
back to the original index function for any other candidate. -/
def prepare (idx : Label Q → ℕ) : Input :=
  let T := Result.target M
  if checkIndex idx 0 T.letters then assemble M c idx else assemble M c T.number

theorem prepare_eq (idx : Label Q → ℕ) :
    prepare M c idx = assemble M c (Result.target M).number := by
  rw [prepare]
  dsimp only
  split
  · rename_i h; rw [checked_index _ _ h]
  · rfl

theorem exact (idx : Label Q → ℕ) :
    (prepare M c idx).tape.Represents (Result.inputWord M c) := by
  rw [prepare_eq, Result.inputWord, initial_size]
  exact fromPackets_exact (target M) (packets_exact c) _ _ _

theorem length (idx : Label Q → ℕ) :
    (prepare M c idx).total = (Result.inputWord M c).length := (exact M c idx).length.symm

/-- Exact random access to the finite input on a two-way blank tape.
Position zero is the initial head position. -/
theorem read (idx : Label Q → ℕ) (i : ℤ) :
    (prepare M c idx).cell i =
      if i < 0 then false else (Result.inputWord M c)[i.toNat]?.getD false := by
  rw [Input.cell, (exact M c idx).cell]

end UTMs.Binary14.Access

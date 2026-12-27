module

public import UTMs.Binary14.Fixed.Count
public import UTMs.Binary14.Result.Size

/-!
# Three concrete binary words

The source is the reflected table with its one preamble state. The
target still has exactly fourteen working states. The three closed
lists are specifications. Keeping them out of native initialization
prevents an executable from allocating them on startup.
-/

@[expose] public section

namespace UTMs.Binary14.Fixed

open List Result Binary.Letter

abbrev Q := Option State

def source := mirror (Repeat.strip machine State.L)

def piece (k : Binary.Kind) := encodeLetter source (broadcast none k)

noncomputable def u := pairs (Encoding.program (target source)) ++
  [false, true, true, false] ++ piece .header

noncomputable def v := piece .L

noncomputable def w := piece .trailer ++ padBits source true ++ [false]

noncomputable def input (k : ℕ) := u ++ copies k v ++ w

theorem first : u.head? = some true := by
  have hp : Encoding.program (target source) ≠ [] :=
    packed_ne_nil (Words.program_size (target source).program_cost)
  obtain ⟨_, _, he⟩ := exists_cons_of_ne_nil hp
  rw [u, he]; rfl

theorem input_first (k : ℕ) : (input k).head? = some true := by
  rw [input, head?_append, head?_append, first]
  rfl

theorem labels : (target source).letters.length = 437315 := by
  rw [Result.target_letters_length]
  rfl

theorem rank : (target source).rank = 19 := by
  rw [Counter.Table.rank, labels]; decide +kernel

theorem cost : (target source).costExp = 52 := by
  rw [Counter.Table.costExp, Counter.Table.logJ, Counter.Table.samples, Counter.Table.r, rank]
  decide +kernel

theorem scale : (target source).scale = 101 := by
  rw [Counter.Table.scale, cost, Counter.Table.logJ, Counter.Table.samples, Counter.Table.r, rank]
  decide +kernel

theorem program_size : (pairs (Encoding.program (target source))).length = 2^107 := by
  rw [Result.program_cells, cost]; rfl

theorem piece_size (k : Binary.Kind) : (piece k).length = 324*2^101 := by
  let T := target source
  have hp : T.period = 18 * T.unitSize := by
    rw [Counter.Table.period, Counter.Table.unitSize]; omega
  unfold piece encodeLetter
  rw [data_length, Counter.uniform_length (fun x => (T.packet_ok x).1),
    length_block, show size (mode false (entry (broadcast (none : Q) k)).long) = 18 from rfl,
    hp, ← scale, ← Counter.Table.scale_eq]
  change _ * (18 * T.unitSize * 18) = 324 * (_ * T.unitSize)
  rw [show (324:ℕ) = 18*18 from rfl]
  exact (show ∀ x y : ℕ, x*(18*y*18) = 18*18*(x*y) from fun x y => by ac_rfl) _ _

private theorem pad_size {α : Type} [DecidableEq α] (M : Binary.Machine α) :
    (padBits M true).length = 9*2^(target M).scale := by
  rw [padBits, data_length, length_replicate, ← Counter.Table.scale_eq,
    show Expansion.phase true = 9 from rfl, Nat.mul_left_comm]

private theorem suffix_size {xs ys : List Bool} (hx : xs.length = 324*2^101)
    (hy : ys.length = 9*2^101) : (xs ++ ys ++ [false]).length = 333*2^101+1 := by
  rw [length_append, length_append, hx, hy]; rfl

theorem lengths : u.length = 388*2^101 + 4 ∧ v.length = 324*2^101 ∧
    w.length = 333*2^101 + 1 := by
  refine ⟨?_, piece_size .L, ?_⟩
  · rw [u, length_append, length_append, program_size, piece_size]
    rfl
  · exact suffix_size (piece_size .trailer) ((pad_size source).trans (congrArg (fun n => 9*2^n) scale))

theorem nonempty : v ≠ [] := by
  intro h
  have hv := lengths.2.1
  rw [h, length_nil] at hv
  exact (by decide : (0:ℕ) ≠ 324*2^101) hv

theorem input_length (k : ℕ) : (input k).length = (721+324*k)*2^101 + 5 := by
  rw [input, length_append, length_append, length_copies, lengths.1, lengths.2.1, lengths.2.2]
  omega

/-- The state before clearing the preamble. The nearest bit comes first. -/
def load (bs : List Bool) : Binary.Config Q := ⟨none, bs, true, []⟩

private theorem layout (xs : List Bool) (p l : List Bool) (k : ℕ)
    (f : Binary.Letter Q → List Bool) :
    pairs p ++ false :: queue (k*0+2)
      ((Binary.middle (load xs)).flatMap f ++ l) =
      (pairs p ++ [false, true, true, false] ++ f (broadcast none .header)) ++
        copies (Binary.number xs) (f (broadcast none .L)) ++
          (f (broadcast none .trailer) ++ l ++ [false]) := by
  simp only [load, Binary.middle, Binary.cells,
    Binary.number, replicate_zero, append_nil, flatMap_append, flatMap_cons, flatMap_nil,
    Repetition.flatMap_replicate, queue, Nat.mul_zero, Nat.zero_add,
    show replicate 2 true = [true, true] from rfl, append_assoc, cons_append, nil_append]

theorem load_word (xs : List Bool) :
    Repeat.word source (load xs) = input (Binary.number xs) := by
  rw [Repeat.word, Encoding.word, Repeat.payload]
  exact layout xs _ _ _ (encodeLetter source)

theorem shape (xs : List Bool) :
    Repeat.word source (reflect (Repeat.start xs)) = input (Repeat.count xs) :=
  load_word (Repeat.preamble xs)

end UTMs.Binary14.Fixed

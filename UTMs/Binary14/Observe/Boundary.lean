module

public import UTMs.Binary14.Observe.Source
public import UTMs.Binary14.Result.Size

/-!
# Decoding at source step boundaries

At time zero the scanned bit is one and a fixed number of cells separate
the head from the gap. At later boundaries the head scans the zero
delimiter. In either case only the scanned bit and the tape to its right
are needed.
-/

@[expose] public section

namespace UTMs.Binary14.Observe

open List State Result Counter

def queueSide (k : ℕ) (b : Bool) (xs : List Bool) :=
  if b then ((b :: xs).drop k).tail else xs

theorem queueSide_input {p : List Bool} (hp : p.head? = some true) (r z : List Bool) :
    let t := (Binary.input L (p ++ false :: r)).tape
    queueSide p.length t.read (t.right ++ z) = r ++ z := by
  obtain ⟨b, u, he⟩ := exists_cons_of_ne_nil (show p ≠ [] by intro h; rw [h] at hp; cases hp)
  rw [he] at hp ⊢
  cases b
  · cases hp
  · change (((true :: u) ++ false :: r ++ z).drop (true :: u).length).tail = r ++ z
    rw [append_assoc, drop_left]; rfl

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

def read (b : Bool) (xs : List Bool) : Option (View Q) :=
  source (parse (target M) (queueSide (2^(Words.depth (target M).costExp+1)) b xs))

/-- Initial inputs and all later boundaries, allowing any initial offset
and any number of dummy letters permitted by the source invariant. -/
inductive Boundary (c : Binary.Config Q) : Config → Prop
  | start {es : Entries Q} (hs : Ready c es) (n : ℕ) :
      Boundary c (Binary.input L (Encoding.word (target M) n (state c.tape.read es)))
  | work {es : Entries Q} {n : ℕ} {s : Config} (hs : Ready c es)
      (ht : (target M).Timed n (state c.tape.read es) s) : Boundary c s

theorem initial_boundary (c : Binary.Config Q) :
    Boundary M c (Binary.input L (Result.inputWord M c)) := .start (initial_ready c) _

variable {M} {c : Binary.Config Q} {s : Config}

/-- Correct even with arbitrarily many additional blanks on the right. -/
theorem Boundary.read_eq (h : Boundary M c s) (k : ℕ) :
    read M s.tape.read (s.tape.right ++ replicate k false) = some (view c) := by
  cases h with
  | @start es hs n =>
    have hp : (pairs (Encoding.program (target M))).head? = some true := by
      have hn : Encoding.program (target M) ≠ [] :=
        packed_ne_nil (Words.program_size (target M).program_cost)
      obtain ⟨_, _, he⟩ := exists_cons_of_ne_nil hn
      rw [he]; rfl
    have hc := Encoding.timed (target M) n (state c.tape.read es) (Expansion.phase_lt _)
    rw [read, ← Result.program_cells, Encoding.word, queueSide_input hp]
    exact (congrArg source (parse_timed hc k)).trans (source_eq hs)
  | work hs ht =>
    have hz : s.tape.read = false := by obtain ⟨_, _, _, _, _, _, rfl⟩ := ht; rfl
    rw [read, hz]
    exact (congrArg source (parse_timed ht k)).trans (source_eq hs)

theorem Boundary.observe (h : Boundary M c s) :
    read M s.tape.read s.tape.right = some (view c) := by
  simpa only [replicate_zero, append_nil] using h.read_eq 0

/-- Two source configurations sharing a physical boundary have identical
states and the same bits at every head-relative position. -/
theorem Boundary.unique {d : Binary.Config Q} (hc : Boundary M c s) (hd : Boundary M d s) :
    view c = view d := Option.some.inj (hc.observe.symm.trans hd.observe)

end UTMs.Binary14.Observe

module

public import UTMs.Binary14.Observe.Progress
public import UTMs.Binary14.Result.OneBlock
public import UTMs.Trace

/-!
# A single readable trace for all three binary machines

There is a strictly increasing schedule starting at time zero. At each
scheduled time the physical tape determines the complete source state
and head-relative tape. The reader needs the source state enumeration
but is independent of the transition rules.
-/

@[expose] public section

namespace UTMs.Binary14.Observe

open State StateTransition Result Counter

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

theorem read_independent (N : Binary.Machine Q) (h : M.states = N.states) :
    read M = read N := by
  have ha : (target M).letters = (target N).letters := by
    simp only [target, Result.table, Result.alphabet, Binary.grammar, Binary.alphabet, h]
  have hl : readLabel (target M) = readLabel (target N) := by
    funext w
    simp only [readLabel, samples, Table.before, Table.h, Table.g, Table.spacing,
      Table.logJ, Table.samples, Table.r, Table.rank, ha]
  funext b xs
  simp only [read, parse, packets, hl, Table.period,
    Table.unitSize, Table.h, Table.g, Table.costExp, Table.spacing, Table.logJ,
    Table.samples, Table.r, Table.rank, ha]

/-- At every observation, adding any finite number of explicit blank
cells beyond the tape leaves the decoded view unchanged. -/
def Shows (c : Binary.Config Q) (t : Tape Bool) : Prop :=
  ∀ k, read M t.read (t.right ++ List.replicate k false) = some (view c)

theorem schedule {c : Binary.Config Q} {w : List Bool}
    (h : Boundary M c (Binary.input L w)) :
    ∃ time : ℕ → ℕ, time 0 = 0 ∧ StrictMono time ∧
      ∀ r, r = C ∨ r = L ∨ r = State.M → ∀ n,
        Option.Rel (Shows M) (runFor M.step n c)
          ((runFor (variant r).step (time n) (Binary.input L w)).map Cfg.tape) := by
  obtain ⟨time, h₀, hinc, ht⟩ := (simulates M).schedule h
  refine ⟨time, h₀, hinc, ?_⟩
  intro r hr n
  have he := Variant.same_tape hr (Binary.input L w).tape (time n)
  change _ = (runFor (variant r).step (time n) (Binary.input L w)).map Cfg.tape at he
  rw [← he]
  change Option.Rel _ _ ((runFor step (time n) (Binary.input L w)).map Cfg.tape)
  have hn := ht n
  generalize runFor M.step n c = a at hn ⊢
  generalize runFor step (time n) (Binary.input L w) = b at hn ⊢
  cases hn with
  | none => exact .none
  | some hu => exact .some hu.read_eq

/-- Starting on the leftmost 1, every source configuration can be read
back in order, even during an infinite run. -/
theorem full_trace (c : Binary.Config Q) :
    ∃ time : ℕ → ℕ, time 0 = 0 ∧ StrictMono time ∧
      ∀ r, r = C ∨ r = L ∨ r = State.M → ∀ n,
        Option.Rel (Shows M) (runFor M.step n c)
          ((runFor (variant r).step (time n) (Binary.input L (Result.inputWord M c))).map
            Cfg.tape) :=
  schedule M (initial_boundary _ _)

/-- The unpadded encoding used by the one-block construction also has
a readable trace, including the source's prefix scan. -/
theorem repeated_trace (q : Q) (xs : List Bool) :
    let N := Repeat.strip M q
    let w := Repeat.leftWord M q ++ copies (Repeat.count xs) (Repeat.piece M q .R) ++
      Repeat.rightWord M q
    ∃ time : ℕ → ℕ, time 0 = 0 ∧ StrictMono time ∧
      ∀ r, r = C ∨ r = L ∨ r = State.M → ∀ n,
        Option.Rel (Shows N) (runFor N.step n (Repeat.start xs))
          ((runFor (variant r).step (time n) (Binary.input L w)).map Cfg.tape) := by
  dsimp only
  rw [← Repeat.shape]
  exact schedule _ (.start (Repeat.ready _) 0)

end UTMs.Binary14.Observe

module

public import UTMs.Grill13.Commands

/-!
# Correctness of the Grill Tag interpreter

Attach harmless padding to the last run, then let it rotate with that run.
The simulation invariant records the number of left boundary visits and
the number of already consumed bits. Neither counter affects the program.
-/

@[expose] public section

namespace UTMs.Grill13

open List StateTransition

/-- Pair each run with its padding count. -/
def fill : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | [k], extra => [(k, extra)]
  | k :: k' :: ks, extra => (k, 0) :: fill (k' :: ks) extra

def word (runs : List (ℕ × ℕ)) : List Bool :=
  runs.flatMap fun (k, extra) => body k extra ++ [true]

@[simp] theorem word_cons (k extra : ℕ) (runs : List (ℕ × ℕ)) :
    word ((k, extra) :: runs) = (body k extra ++ [true]) ++ word runs := by
  simp only [word, flatMap_cons]

theorem fill_program (ks : List ℕ) (extra : ℕ) : (fill ks extra).map Prod.fst = ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    cases ks with
    | nil => rfl
    | cons k' rest => exact congrArg (k :: ·) ih

theorem length_fill (ks : List ℕ) (hn : ks ≠ []) (extra : ℕ) :
    (word (fill ks extra)).length = (word (fill ks 0)).length + extra := by
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    cases ks with
    | nil => simp [fill, body, word]; omega
    | cons k' rest =>
      simp only [fill, word_cons, length_append, ih (by simp)]
      omega

def depth (ks : List ℕ) := Nat.clog 2 (word (fill ks 0)).length

def padded (ks : List ℕ) :=
  fill ks (2 ^ depth ks - (word (fill ks 0)).length)

theorem padded_length (ks : List ℕ) (hn : ks ≠ []) :
    (word (padded ks)).length = 2 ^ depth ks := by
  rw [padded, length_fill ks hn, depth, Nat.add_sub_of_le (Nat.le_pow_clog (by decide : 1 < 2) _)]

def program (ks : List ℕ) : List Sym :=
  (encode (depth ks) (word (padded ks))).map progBit

/-- Executable compiler for a Grill Tag instance. -/
def init (ks : List ℕ) (bs : List Bool) : Config := start (program ks) (bs.map idleBit)

def atRun (d t n : ℕ) (runs : List (ℕ × ℕ)) (bs : List Bool) : Config :=
  send true (memory d t (word runs)) (ready n bs)

theorem init_eq (ks : List ℕ) (bs : List Bool) :
    init ks bs = atRun (depth ks) 0 0 (padded ks) bs := by
  simp [init, program, start, atRun, memory, store, boundary, ready, pad, idle, send, Tape.atRight]

/-- One complete run advances the program cyclically. -/
theorem one_run (d t n k extra : ℕ) (rs : List (ℕ × ℕ)) (b : Bool) (bs : List Bool)
    (hw : (word ((k, extra) :: rs)).length = 2^d) :
    Reaches₁ step (atRun d t n ((k, extra) :: rs) (b :: bs))
      (atRun d (t+(body k extra).length+1) (n+1) (rs ++ [(k, extra)])
        (bs ++ if b then Grill.grill k else [])) := by
  obtain ⟨r, hr, hbody⟩ := run_body n k extra b bs
  rw [word_cons, length_append, length_append, length_singleton] at hw
  rw [atRun, word_cons, append_assoc, singleton_append]
  refine (hr _).trans_left ?_
  refine (hbody.execute d t (true :: word rs) (by simp only [length_cons]; omega)).trans ?_
  rw [cons_append, atRun]
  have hword : word (rs ++ [(k, extra)]) = (word rs ++ body k extra) ++ [true] := by
    simp [word]
  rw [hword]
  exact finish_run _ _ _ _ _ (by rw [length_append]; omega)

inductive Represents : Grill.Config → Config → Prop
  | run (d t n : ℕ) (rs : List (ℕ × ℕ)) (bs : List Bool)
      (hw : (word rs).length = 2^d) (hn : rs ≠ []) :
      Represents ⟨rs.map Prod.fst, bs⟩ (atRun d t n rs bs)

theorem interpreter : Simulates Grill.step step Represents where
  step := by
    rintro _ _ z ⟨d, t, n, rs, bs, hw, hn⟩ hz
    obtain ⟨⟨k, extra⟩, rs, rfl⟩ := exists_cons_of_ne_nil hn
    cases bs with
    | nil => cases hz
    | cons b bs =>
      cases hz
      refine ⟨_, ?_, one_run d t n k extra rs b bs hw⟩
      rw [show (map Prod.fst rs ++ [k]) = map Prod.fst (rs ++ [(k, extra)]) by simp]
      apply Represents.run
      · simpa [word, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hw
      · simp
  stop := by
    rintro _ _ ⟨d, t, n, rs, bs, _, hn⟩ hz
    obtain ⟨⟨k, extra⟩, rs, rfl⟩ := exists_cons_of_ne_nil hn
    cases bs with
    | nil => exact ready_empty n _
    | cons => cases hz

/-- Halting and divergence agree for all nonempty programs and finite queues. -/
theorem interpreter_correct (ks : List ℕ) (bs : List Bool) (hn : ks ≠ []) :
    Halts step (init ks bs) ↔ Halts Grill.step ⟨ks, bs⟩ := by
  rw [init_eq]
  apply interpreter.halts_iff
  have hp : (padded ks).map Prod.fst = ks := fill_program ks _
  have hne : padded ks ≠ [] := by intro h; rw [h] at hp; exact hn hp.symm
  simpa only [hp] using Represents.run (depth ks) 0 0 (padded ks) bs (padded_length ks hn) hne

end UTMs.Grill13

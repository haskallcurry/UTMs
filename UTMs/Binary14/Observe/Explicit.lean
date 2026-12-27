module

public import UTMs.Binary14.Observe.Variants

/-!
# An explicit observation rule for every finite binary source

Start in L on the leftmost 1. Count D0 transitions and read the tape
just after the indicated count. The count is primitive recursive and
depends only on the number of source states, the initial row size and
the desired step. The decoder uses the state names but never the source
transition rules.
-/

@[expose] public section

namespace UTMs.Binary14.Observe

open State Watch Result

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

theorem events_independent {R : Type} [DecidableEq R] (N : Binary.Machine R)
    (h : M.states.length = N.states.length) : events M = events N := by
  funext s j
  simp only [events, Counter.Table.costExp, Counter.Table.logJ, Counter.Table.samples,
    Counter.Table.r, Counter.Table.rank, Result.target_letters_length, h]

theorem events_primrec : Primrec₂ (events M) := by
  open Primrec in
  have hp : Primrec (fun j : ℕ => 8^j) :=
    (pow_two.comp (nat_mul.comp (const 3) .id)).of_eq fun _ => by rw [Nat.pow_mul]; rfl
  open Primrec in
  exact (nat_mul.comp (nat_mul.comp (nat_mul.comp (const 496) fst)
    (nat_sub.comp (hp.comp snd) (const 1))) (const _)).to₂

theorem sample_form (j : ℕ) (t : Tape Bool) :
    sample M j t = if j = 0 then read M t.read t.right else read M false (false :: t.right) :=
  rfl

theorem sample_independent (N : Binary.Machine Q) (h : M.states = N.states) :
    sample M = sample N := by
  funext j t
  rw [sample_form, sample_form, read_independent M N h]

open Primrec in
theorem sample_primrec [Primcodable Q] :
    Primrec₂ (fun j (x : Config) => sample M j x.tape) := by
  have hc := Cfg.primrec_components (Γ := Bool) (Q := State)
  have hz : Primrec fun c : Config => c.tape.read := fst.comp (snd.comp (snd.comp hc))
  have hr : Primrec fun c : Config => c.tape.right := snd.comp (snd.comp (snd.comp hc))
  change Primrec (fun z : ℕ × Config => sample M z.1 z.2.tape)
  simp only [sample_form]
  exact Primrec.ite (Primrec.eq.comp fst (const 0))
    ((read_primrec M).comp (hz.comp snd) (hr.comp snd))
    ((read_primrec M).comp (const false) (list_cons.comp (const false) (hr.comp snd)))

variable {r : State} (hr : r = C ∨ r = L ∨ r = State.M)
include hr

/-- At the scheduled D0 count the simulated configuration is readable
from the tape. A count corresponding to a step past the source halt is
never reached. This single equality covers finite and infinite runs. -/
theorem counted_trace (c : Binary.Config Q) (j : ℕ) :
    (monitor (variant r).step (events M (initial c).length j)
        (Binary.input L (Result.inputWord M c))).map (fun x => sample M j x.tape) =
      (Part.ofOption (runFor M.step j c)).map (fun d => some (view d)) := by
  rw [Variant.monitor_input hr]
  exact counted (initial_ready c) _ _

/-- For the one-block input the initial row size is the number of copies
plus the header and trailer. -/
theorem counted_repeated (q : Q) (xs : List Bool) (j : ℕ) :
    let N := Repeat.strip M q
    let w := Repeat.leftWord M q ++ copies (Repeat.count xs) (Repeat.piece M q .R) ++
      Repeat.rightWord M q
    (monitor (variant r).step (events N (Repeat.count xs + 2) j)
        (Binary.input L w)).map (fun x => sample N j x.tape) =
      (Part.ofOption (runFor N.step j (Repeat.start xs))).map (fun d => some (view d)) := by
  dsimp only
  rw [Variant.monitor_input hr, ← Repeat.shape M q, ← Repeat.size (Q := Q)]
  exact counted (M := Repeat.strip M q) (Repeat.ready (Repeat.start xs)) 0 j

end UTMs.Binary14.Observe

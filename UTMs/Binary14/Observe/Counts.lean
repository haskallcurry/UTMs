module

public import UTMs.Binary14.Observe.Last

/-!
# Closed formula for the observation count

The j-th source configuration is visible after 496 s (8^j - 1) full
packet operations, where s is the number of initial letters. Each full
packet costs exactly one program period of D0 events.
-/

@[expose] public section

namespace UTMs.Binary14.Observe

open Result Counter Watch State

def ticks (s j : ℕ) := 496*s*(8^j-1)

theorem ticks_zero (s : ℕ) : ticks s 0 = 0 := by simp [ticks]

theorem ticks_succ (s j : ℕ) : ticks s (j+1) = 3472*s + ticks (8*s) j := by
  have hp : 0 < 8^j := Nat.pow_pos (by decide)
  have he : 8^(j+1)-1 = 7 + 8*(8^j-1) := by rw [Nat.pow_succ]; omega
  rw [ticks, ticks, he, Nat.mul_add, ← Nat.mul_assoc (496*s) 8]
  have h₁ : 496*s*7 = 3472*s := by omega
  have h₂ : 496*s*8 = 496*(8*s) := by omega
  rw [h₁, h₂]

theorem ticks_pos {s j : ℕ} (hs : 0 < s) (hj : 0 < j) : 0 < ticks s j := by
  cases j with
  | zero => omega
  | succ j => rw [ticks_succ]; omega

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

def events (s j : ℕ) := ticks s j * 2^Words.depth (target M).costExp

variable {M} {c d : Binary.Config Q} {es : Entries Q} {j : ℕ}

theorem events_pos (hs : Ready c es) (hj : 0 < j) : 0 < events M es.length j :=
  Nat.mul_pos (ticks_pos (by have := size_bound hs; omega) hj) (Nat.two_pow_pos _)

theorem running_ticks (hs : Ready c es) (hr : runFor M.step j c = some d) :
    ∃ ys, Ready d ys ∧
      runFor (target M).tick (ticks es.length j) (state c.tape.read es) =
        some (state d.tape.read ys) := by
  induction j generalizing c es with
  | zero => cases hr; exact ⟨es, hs, by rw [ticks_zero]; rfl⟩
  | succ j ih =>
    rw [runFor] at hr
    obtain ⟨e, he, hx⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨ms, hu, hl, h₁⟩ := simulate_one M hs he
    obtain ⟨ys, hy, h₂⟩ := ih hu hx
    refine ⟨ys, hy, ?_⟩
    rw [ticks_succ, ← hl, runFor_add, h₁, Option.bind_some, h₂]

theorem stopped_events {n : ℕ} {s : Config} (hs : Ready c es)
    (ht : (target M).Timed n (state c.tape.read es) s) (hr : runFor M.step j c = none) :
    watch (events M es.length j) s = Part.none := by
  induction j generalizing c es n s with
  | zero => cases hr
  | succ j ih =>
    rw [events, ticks_succ, Nat.add_mul]
    cases he : M.step c with
    | none => exact none_of_le (before_next hs ht he) (Nat.le_add_right _ _)
    | some e =>
      rw [runFor, he, Option.bind_some] at hr
      have hj : 0 < j := by cases j with | zero => cases hr | succ _ => omega
      obtain ⟨ms, hu, hl, h₁⟩ := simulate_one M hs he
      have := size_bound hs
      obtain ⟨u, hv, h₂⟩ := ht.span_many (by omega) h₁
      rw [← hl, ← events, h₂.skip (events_pos hu hj (M := M))]
      exact ih hu hv hr

/-- At time zero use the input decoder. After a positive event count
the marker is already behind the head. -/
def sample (M : Binary.Machine Q) (j : ℕ) (t : Tape Bool) :=
  if j = 0 then read M t.read t.right
  else source (parse (target M) (false :: t.right))

theorem sample_eq {n : ℕ} {s x : Config} (hs : Ready c es)
    (ht : (target M).Timed n (state c.tape.read es) s)
    (hx : x.tape.right = suffix s) (hj : 0 < j) : sample M j x.tape = some (view c) := by
  obtain ⟨hq, u, v, t, hu, hv, rfl⟩ := ht
  rw [sample, ite_eq_right (by omega), hx, suffix_layout]
  have he := parse_queue 0 0 hu hv hq
  rw [List.replicate_zero, List.append_nil] at he
  exact (congrArg source he).trans (source_eq hs)

theorem running_events (hs : Ready c es) (n : ℕ) (hr : runFor M.step j c = some d) :
    ∃ x ∈ watch (events M es.length j)
        (Binary.input L (Encoding.word (target M) n (state c.tape.read es))),
      sample M j x.tape = some (view d) := by
  by_cases hj : j = 0
  · subst j; cases hr
    have hu : Boundary M c (Binary.input L (Encoding.word (target M) n (state c.tape.read es))) :=
      .start hs n
    rw [events, ticks_zero, Nat.zero_mul]
    exact ⟨_, Part.mem_some _, hu.observe⟩
  have hj' : 0 < j := by omega
  have ht := Encoding.timed (target M) n (state c.tape.read es) (Expansion.phase_lt _)
  rw [first_event _ _ _ (events_pos hs hj')]
  obtain ⟨ys, hy, h⟩ := running_ticks hs hr
  have := size_bound hs
  obtain ⟨s, hu, _, x, hx, hq, _⟩ := ht.span_many (ticks_pos (by omega) hj') h
  exact ⟨x, hx, sample_eq hy hu hq hj'⟩

theorem counted (hs : Ready c es) (n j : ℕ) :
    (watch (events M es.length j)
        (Binary.input L (Encoding.word (target M) n (state c.tape.read es)))).map
        (fun x => sample M j x.tape) =
      (Part.ofOption (runFor M.step j c)).map (fun d => some (view d)) := by
  cases hr : runFor M.step j c with
  | none =>
    have hj : 0 < j := by cases j with | zero => cases hr | succ _ => omega
    have ht := Encoding.timed (target M) n (state c.tape.read es) (Expansion.phase_lt _)
    rw [first_event _ _ _ (events_pos hs hj), stopped_events hs ht hr, Part.map_none]
    exact (Part.map_none _).symm
  | some d =>
    obtain ⟨x, hx, he⟩ := running_events hs n hr
    rw [Part.eq_some_iff.mpr hx]
    exact congrArg Part.some he

end UTMs.Binary14.Observe

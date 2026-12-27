module

public import UTMs.Binary14.Fixed.Mirror

/-!
# A left-side result with one varying stack

The preamble now runs leftwards. The stack to its right starts empty.
After the preamble, at most one significant bit on that side can be
added at each step. This gives the bound needed by the rounding decoder.
-/

@[expose] public section

namespace UTMs.Binary14.Fixed

open StateTransition Result Result.Repeat
open Repetition (embed)

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (q : Q)

theorem padded_left (xs : List Bool) :
    (eval M.step (padded q xs)).map (answer ∘ reflect) =
      (eval M.step (Binary.input q xs)).map (answer ∘ reflect) := by
  have he : Binary.middle (reflect (padded q xs)) =
      Binary.middle (reflect (Binary.input q xs)) := by
    simp only [Binary.middle, Binary.cells, reflect, padded, Binary.input, Tape.atRight,
      number_zeros, Binary.number]
  have hw : Result.inputWord (mirror M) (reflect (padded q xs)) =
      Result.inputWord (mirror M) (reflect (Binary.input q xs)) := by
    simp only [Result.inputWord, Result.initial, he]
    rfl
  rw [← Part.map_map, ← Part.map_map, ← reflect_eval, ← reflect_eval,
    ← Result.universal, ← Result.universal, hw]

omit [DecidableEq Q] in
theorem size_reflect (xs : List Bool) :
    (entries (reflect (Repeat.start (Q := Q) xs))).length = (entries (Repeat.start (Q := Q) xs)).length := by
  simp [entries, reflect, Repeat.start, Binary.middle, Binary.cells, Binary.number]

theorem left_output (xs : List Bool) :
    compute Repeat.read (Repeat.word (mirror (strip M q)) (reflect (Repeat.start xs))) =
      (eval M.step (Binary.input q xs)).map (answer ∘ reflect) := by
  rw [← padded_left M q]
  by_cases hh : Halts M.step (padded q xs)
  · obtain ⟨d, hd⟩ := Part.dom_iff_mem.mp hh
    obtain ⟨hr, hstop⟩ := mem_eval.mp hd
    obtain ⟨n, hn, _⟩ := embed_run q hr
    have hu : runFor (mirror (strip M q)).step (xs.length+5+n) (reflect (Repeat.start xs)) =
        some (reflect (embed d)) := by
      rw [reflect_run, runFor_add, enter M q, Option.bind_some, hn]
      rfl
    have hv : answer (reflect (embed d)) < 2^(xs.length+5+n) := by
      have hb := left_bound hn (k := 0) (by
        change Binary.number (List.replicate (xs.length + 5) false) < 2^0
        rw [number_zeros]; decide)
      rw [Nat.zero_add] at hb
      refine lt_of_lt_of_le (b := 2^(n+1)) ?_ (Nat.pow_le_pow_right (by decide) (by omega))
      change 2 * Binary.number (embed d).tape.left + (embed d).tape.read.toNat < _
      have := Bool.toNat_le (embed d).tape.read
      rw [Nat.pow_succ]
      omega
    have hs : (mirror (strip M q)).step (reflect (embed d)) = none := by
      rw [reflect_step, embed_step, hstop]; rfl
    have hb := log_size (Q := Q) xs
    rw [correct hu hs (by rw [size_reflect]; exact odd xs) (by rw [size_reflect]; omega) hv,
      Part.eq_some_iff.mpr hd]
    rfl
  · have hn : ¬ Halts machine.step (Binary.input .L
        (Repeat.word (mirror (strip M q)) (reflect (Repeat.start xs)))) := by
      rw [Repeat.halts_iff, Halts, reflect_eval]
      exact mt (enter_halts M q xs).mp hh
    exact Part.ext (fun v => iff_of_false (fun h => hn h.choose) (fun h => hh h.choose))

end UTMs.Binary14.Fixed

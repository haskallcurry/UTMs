module

public import UTMs.FourFive.Read
public import UTMs.Binary14.Dense.Numeric

/-!
# Simulating an arbitrary binary Turing machine

Use the dense four-position table with its checked alphabet reduction.
The numerical result is the binary number beginning under the final
source head, read rightward with the least significant bit first.
-/

@[expose] public section

namespace UTMs.FourFive

open List StateTransition
open Binary14.Compact (target phase_lt short_length initial_short packet_count packet_simulation)
open Binary14.Reduce.Numeric (plan certified active)
open Binary14.Dense.Numeric (layout)
open Binary14.Result (initial initial_ready initial_length size_bound answer)

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

def seed := (plan M).convert (target M) (Binary14.Reduce.Numeric.start c)

def padding := width (layout M).h (initial c).length - ((payload (layout M) (seed M c)).length+2)

def word := input (layout M) (seed M c) (padding M c)

theorem clean : Sym.blank ∉ word M c := no_blank _ _ _

theorem seed_lt : (seed M c).pos < 4 := phase_lt _

theorem seed_length : (seed M c).data.length = 4*(initial c).length := by
  rw [seed,Binary14.Reduce.Plan.convert,length_map]
  exact short_length (initial_short c)

theorem fits {s q h n : ℕ} (hs : 2 ≤ s) (hq : q < 4) (hp : 0 < h)
    (he : n ≤ (312*(4*s)+78*q)*h) : width h s - (n+2) + 2 + n = width h s := by
  have ha : (312*(4*s)+78*q+2)*h ≤ width h s := by
    rw [width, ← Nat.mul_assoc _ 100 h]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul] at ha
  omega

theorem initial_span :
    span (padding M c) (payload (layout M) (seed M c)) =
      width (layout M).h (initial c).length := by
  have he := payload_bound (layout M) (seed M c)
  rw [seed_length] at he
  have hs := size_bound (initial_ready c)
  exact fits (by omega) (seed_lt M c) (layout M).h_pos he

theorem halts_iff : Halts step (start (word M c)) ↔ Halts M.step c := by
  refine (correct (layout M) (seed M c) _ (seed_lt M c)).trans ?_
  exact ((certified M).halts (active M c)).trans
    ((packet_simulation M).halts_iff ⟨_, initial_ready c, rfl⟩)

theorem output {d : Binary.Config Q} (hd : d ∈ eval M.step c) :
    ∃ z ∈ eval step (start (word M c)), read (measure z.tape) = answer d := by
  obtain ⟨hr,hh⟩ := mem_eval.mp hd
  obtain ⟨t,ht⟩ := runFor_of_reaches hr
  obtain ⟨k,hk,he,hb⟩ := packet_count (initial_ready c) ht hh
  have hu := ((certified M).run (active M c) hk).2
  obtain ⟨z,hz,hm⟩ := result (layout M) (seed M c) (q := 3) (k := k) (padding M c)
    (seed_lt M c) hu
  rw [initial_span] at hm
  exact ⟨z,hz,read_eq ⟨_, initial_length c⟩ (by rw [hm, read_clock]) he hb⟩

def compute (decode : ℕ → ℕ) (u : List Sym) : Part ℕ :=
  (eval step (start u)).map (fun c => decode (measure c.tape))

/-- The two partial results agree, including divergence. -/
theorem universal :
    compute read (word M c) = (eval M.step c).map answer := by
  rw [compute]
  by_cases hh : Halts M.step c
  · obtain ⟨d,hd⟩ := Part.dom_iff_mem.mp hh
    obtain ⟨t, ht, he⟩ := output M c hd
    rw [Part.eq_some_iff.mpr hd, Part.eq_some_iff.mpr ht]
    exact congrArg Part.some he
  · have hn := mt (halts_iff M c).mp hh
    rw [Part.eq_none_iff'.mpr hn,Part.eq_none_iff'.mpr hh,Part.map_none,Part.map_none]

end UTMs.FourFive

module

public import UTMs.Binary14.Observe.Tally

/-!
# The two physical measurements at a halt

A full packet contributes 18 units to the gap length and 32 units to
the event count. The initial offset contributes only to the gap. The
scale of a unit is a power of two and both final multipliers are odd.
-/

@[expose] public section

namespace UTMs.Binary14.Observe

open State StateTransition Result Watch

def packetSteps (s t y : ℕ) := 1712*s*2^(3*t) + y - 496*s

def totalD (scale k : ℕ) := (32*k + 17)*2^scale + 1

def gapSize (scale k : ℕ) := (18*k + 17)*2^scale + 3

structure Measured (r : State) (w : List Bool) (g e : ℕ) : Prop where
  output : ∃ c ∈ eval (variant r).step (Binary.input L w), gap c.tape = g
  count : tally (variant r).step (Binary.input L w) = Part.some e

variable {r : State} (h : r = C ∨ r = L ∨ r = M)
include h in
theorem packet_measures {α : Type} [DecidableEq α] {T : Counter.Table α}
    {c : Counter.Cfg α} {k : ℕ} (hq : c.pos < 18) (hr : runFor T.tick k c = some ⟨17, []⟩)
    (offset : ℕ) :
    Measured r (Encoding.word T offset c) (gapSize T.scale (offset+k)) (totalD T.scale k) := by
  have ht := Encoding.timed T offset c hq
  obtain ⟨u, hu, hw⟩ := ht.advance_many hr
  obtain ⟨z, hz, hg⟩ := hu.end_gap
  have he : z ∈ eval machine.step (Binary.input L (Encoding.word T offset c)) := by
    rw [Encoding.left_start, reaches_eval hw]; exact hz
  constructor
  · apply (Part.mem_map_iff (fun z : Config => gap z.tape)).mp
    rw [Binary.input, Variant.same_result h _ gap]
    exact (Part.mem_map_iff _).mpr ⟨z, he, hg⟩
  · exact (input_total hq hr offset h).tally_eq ((Variant.equivalent h _).mpr he.choose)

variable {α : Type} [DecidableEq α] {T : Binary.Machine α} {c d : Binary.Config α}
    {t : ℕ} {es : Entries α}

include h in
theorem measures (hs : Ready c es) (hr : runFor T.step t c = some d) (hd : T.step d = none)
    (offset : ℕ) :
    let k := packetSteps es.length t (answer d)
    let scale := (target T).scale
    Measured r (Encoding.word (target T) offset (state c.tape.read es))
      (gapSize scale (offset+k)) (totalD scale k) := by
  obtain ⟨k, hk, he⟩ := Repeat.packet_count hs hr hd
  dsimp only [packetSteps]
  rw [← he, Nat.add_sub_cancel]
  exact packet_measures h (Expansion.phase_lt _) hk offset

include h in
theorem unpadded (hr : runFor T.step t c = some d) (hd : T.step d = none) :
    let k := packetSteps (Repeat.entries c).length t (answer d)
    let scale := (target T).scale
    Measured r (Repeat.word T c) (gapSize scale k) (totalD scale k) := by
  simpa only [Nat.zero_add, Repeat.word] using measures h (Repeat.ready c) hr hd 0

include h in
theorem padded (hr : runFor T.step t c = some d) (hd : T.step d = none) :
    let s := (Result.initial c).length
    let k := packetSteps s t (answer d)
    let scale := (target T).scale
    Measured r (Result.inputWord T c) (gapSize scale (496*s+k)) (totalD scale k) :=
  measures h (initial_ready c) hr hd _

/-- Reconstruct the run length from the number of events on a tape
with no initial offset. -/
def fromD (e : ℕ) :=
  let m := oddPart (e-1)
  (18*(m/32) + 17)*((e-1)/m) + 3

theorem fromD_total (scale k : ℕ) : fromD (totalD scale k) = gapSize scale k := by
  dsimp only [fromD, totalD, gapSize]
  rw [Nat.add_sub_cancel, oddPart_scale _ _ (by omega),
    Nat.mul_div_cancel_left _ (show 0 < 32*k+17 by omega),
    show (32*k + 17)/32 = k by omega]

open Primrec in
theorem fromD_primrec : Primrec fromD := by
  have he := nat_sub.comp .id (const 1)
  have hm := oddPart_primrec.comp he
  exact nat_add.comp (nat_mul.comp
    (nat_add.comp (nat_mul.comp (const 18) (nat_div.comp hm (const 32))) (const 17))
    (nat_div.comp he hm)) (const 3)

end UTMs.Binary14.Observe

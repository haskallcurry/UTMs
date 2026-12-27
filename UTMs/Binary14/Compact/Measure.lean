module

public import UTMs.Binary14.Compact.Padding
public import UTMs.Binary14.Observe.Measure

/-!
# Exact D0 counts for the compact program

A full packet takes 256H commands. The last three counter units
consume 117H deletions, followed by one attempt on the empty queue.
Here H is a power of two depending only on the source alphabet.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open State StateTransition Watch
open Result (answer initial initial_ready initial_length gap)
open Observe (Measured)

def packetSteps (s t y : ℕ) := 102*(s*8^t)+y-27*s

def totalD (scale k : ℕ) := (256*k+117)*2^scale+1

def gapSize (scale s k : ℕ) := bias (2^scale) s + (4*k+3)*39*2^scale + 3

namespace Frame

variable {α : Type} [Nonempty α] {T : Rules α} {P : Frame T} {g : ℕ} {s : Config}

theorem residual_total (h : P.Timed g ⟨3,[]⟩ s) :
    Total step (117*2^P.scale + 1) s := by
  have he := h.last.2
  rw [← P.scale_eq, show 117*(2*P.h) = 3*(2*P.unitSize) by rw [unitSize]; omega]
  exact he

theorem packet_total {k : ℕ} {c : Counter.Cfg α} (h : P.Timed g c s)
    (hr : runFor T.tick k c = some ⟨3, []⟩) :
    Total step (totalD P.scale k) s := by
  by_cases hk : k = 0
  · subst k; cases hr; exact residual_total h
  obtain ⟨_, hu, hs⟩ := h.span_many (by omega) hr
  have ht := hs.total (by omega) (residual_total hu)
  rw [depth, Nat.pow_add, show (2:ℕ)^8 = 256 from rfl, ← Nat.mul_assoc,
    Nat.mul_comm k, ← Nat.add_assoc, ← Nat.add_mul] at ht
  exact ht

theorem input_total {k : ℕ} {c : Counter.Cfg α} (hq : c.pos < 4)
    (hr : runFor T.tick k c = some ⟨3, []⟩) (g : ℕ)
    {r : State} (h : r = C ∨ r = L ∨ r = M) :
    Total (variant r).step (totalD P.scale k) (Binary.input L (P.input g c)) := by
  have hn := packet_total (P.timed g c hq) hr
  rw [Total, Variant.monitor_input h, Variant.monitor_input h, first_event _ _ _
    (by rw [totalD]; omega), first_event _ _ _ (by omega)]
  exact hn

end Frame

namespace Rules

variable {α : Type} [Nonempty α] {T : Rules α} {g : ℕ} {s : Config}

theorem residual_total (h : T.Timed g ⟨3,[]⟩ s) :
    Total step (117*2^T.scale + 1) s :=
  Frame.residual_total (P := T.frame) h

theorem packet_total {k : ℕ} {c : Counter.Cfg α} (h : T.Timed g c s)
    (hr : runFor T.tick k c = some ⟨3, []⟩) :
    Total step (totalD T.scale k) s :=
  Frame.packet_total (P := T.frame) h hr

theorem input_total {k : ℕ} {c : Counter.Cfg α} (hq : c.pos < 4)
    (hr : runFor T.tick k c = some ⟨3, []⟩) (g : ℕ)
    {r : State} (h : r = C ∨ r = L ∨ r = M) :
    Total (variant r).step (totalD T.scale k) (Binary.input L (T.input g c)) :=
  Frame.input_total (P := T.frame) hq hr g h

end Rules

variable {α : Type} [DecidableEq α] {T : Binary.Machine α} {c d : Binary.Config α}
    {t : ℕ} {r : State} (h : r = C ∨ r = L ∨ r = M)
include h

theorem measures (hr : runFor T.step t c = some d) (hd : T.step d = none) :
    let k := packetSteps (letters c) t (answer d)
    let scale := exponent T.states.length
    Measured r (inputWord T c) (gapSize scale (letters c) k) (totalD scale k) := by
  dsimp only [packetSteps, gapSize]
  rw [letters_ok, ← scale_eq]
  obtain ⟨k, hk, he, _⟩ := packet_count (initial_ready c) hr hd
  rw [← he, Nat.add_sub_cancel]
  let g := bias (2^(target T).scale) (initial c).length
  obtain ⟨m, z, hz, hg, hm, _⟩ := measure (initial_ready c) hr hd g
  have hh : m = k := by omega
  subst m
  have hy : ∃ y ∈ eval (variant r).step (Binary.input L (inputWord T c)),
      gap y.tape = g + (4*k+3)*39*2^(target T).scale + 3 := by
    apply (Part.mem_map_iff (fun z : Config => gap z.tape)).mp
    rw [Binary.input, Variant.same_result h _ gap]
    exact (Part.mem_map_iff _).mpr ⟨z, hz, hg⟩
  exact ⟨hy, (Rules.input_total (phase_lt _) hk g h).tally_eq hy.choose_spec.1.choose⟩

theorem file_measures (hr : runFor T.step t c = some d) (hd : T.step d = none) :
    let k := packetSteps (letters c) t (answer d)
    let scale := exponent T.states.length
    Measured r (fileWord T c) (gapSize scale (letters c) k) (totalD scale k) := by
  have hh := measures h hr hd
  constructor
  · apply (Part.mem_map_iff (fun z : Config => gap z.tape)).mp
    rw [Padding.same_output (variant r) (file_padding T c) (fun n => n)]
    exact (Part.mem_map_iff _).mpr hh.output
  · rw [Padding.same_count _ (file_padding T c)]
    exact hh.count

end UTMs.Binary14.Compact

module

public import UTMs.Binary14.Reduce.Decision

/-!
# A smaller program for the same binary decision

The refinement need only preserve the packet count and its terminal
position. An observer can still read the final bit using the original
gap or D0 decoder. Identification of intermediate records need not
survive merging.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce.Decision

open List StateTransition Watch
open Poly (initial target read readD)

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q) (r : Route)
    {w : List Bool} (hw : Compact.Padding.More (Binary.input .L (word M c)) (Binary.input .L w))

include hw

theorem halts : Halts r.tm.step (Binary.input .L w) ↔ Halts M.step c := by
  refine ((certified M).binary 0 (active M c) r hw).trans ?_
  exact (Poly.packet_simulation M).halts_iff ⟨_,_,Poly.load_stores c,rfl⟩

theorem measures {k : ℕ}
    (hk : runFor (target M).rules.tick k (initial M c) = some ⟨3,[]⟩) :
    Observed r w (Poly.finalGap (rules M).scale k) (Compact.totalD (rules M).scale k) := by
  have hh := (certified M).measures 0 (active M c) r hk hw
  dsimp only at hh
  rw [Nat.zero_add] at hh
  exact hh

theorem universal :
    (eval r.tm.step (Binary.input .L w)).map (fun z => read (Result.gap z.tape)) =
      (eval M.step c).map (fun d => d.tape.read) ∧
    (tally r.tm.step (Binary.input .L w)).map readD =
      (eval M.step c).map (fun d => d.tape.read) := by
  by_cases hh : Halts M.step c
  · obtain ⟨d,hd⟩ := Part.dom_iff_mem.mp hh
    obtain ⟨hr,hs⟩ := mem_eval.mp hd
    obtain ⟨t,ht⟩ := runFor_of_reaches hr
    obtain ⟨_,_,hb,hk⟩ := Poly.complete M ht hs
    obtain ⟨hg,he⟩ := measures M c r hw hk
    have hu := congrArg (Part.map read) hg
    rw [Part.map_map,Part.map_some,Poly.read_gap] at hu
    rw [he,Part.map_some,Poly.read_events,Part.eq_some_iff.mpr hd,Part.map_some]
    simp only [hb] at hu ⊢
    exact ⟨hu,rfl⟩
  · have hn := mt (halts M c r hw).mp hh
    have he := mt (tally_dom r.tm.step (Binary.input .L w)).mp hn
    rw [Part.eq_none_iff'.mpr hn,Part.eq_none_iff'.mpr he,Part.eq_none_iff'.mpr hh,
      Part.map_none,Part.map_none,Part.map_none]
    exact ⟨rfl,rfl⟩

omit hw in
theorem file_universal :
    (eval r.tm.step (Binary.input .L (fileWord M c))).map (fun z => read (Result.gap z.tape)) =
      (eval M.step c).map (fun d => d.tape.read) ∧
    (tally r.tm.step (Binary.input .L (fileWord M c))).map readD =
      (eval M.step c).map (fun d => d.tape.read) :=
  universal M c r (padding M c)

end UTMs.Binary14.Reduce.Decision

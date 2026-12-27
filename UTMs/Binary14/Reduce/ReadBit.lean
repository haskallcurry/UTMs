module

public import UTMs.Binary14.Reduce.Program
public import UTMs.Binary14.Poly.Bound

/-!
# Reading a decision from a reduced program

Any simulation with an even number of packet operations exactly for
a true answer can use the same gap and event decoders. A bound on the
number of input and executed packets controls the physical running time.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce

open List StateTransition Watch
open Poly (read readD)

theorem read_bit {Q : Type} (M : Binary.Machine Q) (c : Binary.Config Q) (r : Route)
    (w : List Bool) (s : ℕ) (halts : Halts r.tm.step (Binary.input .L w) ↔ Halts M.step c)
    (done : ∀ {d t}, runFor M.step t c = some d → M.step d = none →
      ∃ k, (k%2 = 0 ↔ d.tape.read = true) ∧ Observed r w (Poly.finalGap s k) (Compact.totalD s k)) :
    (eval r.tm.step (Binary.input .L w)).map (fun z => read (Result.gap z.tape)) =
      (eval M.step c).map (fun d => d.tape.read) ∧
    (tally r.tm.step (Binary.input .L w)).map readD =
      (eval M.step c).map (fun d => d.tape.read) := by
  by_cases hh : Halts M.step c
  · obtain ⟨d,hd⟩ := Part.dom_iff_mem.mp hh
    obtain ⟨hr,hs⟩ := mem_eval.mp hd
    obtain ⟨t,ht⟩ := runFor_of_reaches hr
    obtain ⟨_,hb,hg,he⟩ := done ht hs
    have hu := congrArg (Part.map read) hg
    rw [Part.map_map,Part.map_some,Poly.read_gap] at hu
    rw [he,Part.map_some,Poly.read_events,Part.eq_some_iff.mpr hd,Part.map_some]
    simp only [hb] at hu ⊢
    exact ⟨hu,rfl⟩
  · have hn := mt halts.mp hh
    have he := mt (tally_dom r.tm.step (Binary.input .L w)).mp hn
    rw [Part.eq_none_iff'.mpr hn,Part.eq_none_iff'.mpr he,Part.eq_none_iff'.mpr hh,
      Part.map_none,Part.map_none,Part.map_none]
    exact ⟨rfl,rfl⟩

theorem Plan.Valid.frame_bound {α : Type} {T : Compact.Rules α} {p : Plan α}
    {c : Counter.Cfg α} {roots : List α} (h : p.Valid T roots) (hc : p.Active T c)
    (P : Compact.Frame (p.rules T)) (r : Route) {k : ℕ} (hk : runFor T.tick k c = some ⟨3,[]⟩)
    {w : List Bool} (hw : Compact.Padding.More (Binary.input .L (P.input 0 (p.convert T c)))
      (Binary.input .L w)) (hq : c.pos = 0) {b : ℕ} (he : c.data.length+k+1 ≤ b) :
    ∃ n, n ≤ 150*(b*2^P.depth)^2 ∧ r.Finishes (Binary.input .L w) n := by
  let a := p.convert T c
  obtain ⟨n,hs,hn⟩ := Motion.Timing.steps_bound P (show a.pos = 0 from hq) (h.end_run hc hk)
  have hw' : Motion.Stops .C w n :=
    (Motion.variant_stops (.inl rfl) (w := P.input 0 a) hs).padding hw
  rw [Motion.Stops,variant_C] at hw'
  obtain ⟨x,y,z,hz,hb,ht⟩ := Route.halt_times _ n hw'
  have hp := Nat.pow_le_pow_left (Nat.mul_le_mul_right (2^P.depth) he) 2
  have hl := Poly.delay_le r x y z n hz hb
  refine ⟨_,?_,ht r⟩
  rw [show a.data.length = c.data.length from length_map _] at hn
  omega

theorem Plan.Valid.moves_bound {α : Type} {T : Compact.Rules α} {p : Plan α}
    {c : Counter.Cfg α} {roots : List α} (h : p.Valid T roots) (hc : p.Active T c)
    (r : Route) {k : ℕ} (hk : runFor T.tick k c = some ⟨3,[]⟩)
    {w : List Bool} (hw : Compact.Padding.More (Binary.input .L (p.word T c 0))
      (Binary.input .L w)) (hq : c.pos = 0) {b : ℕ} (he : c.data.length+k+1 ≤ b) :
    ∃ n, n ≤ 150*(b*2^(p.rules T).depth)^2 ∧ r.Finishes (Binary.input .L w) n :=
  h.frame_bound hc (p.rules T).frame r hk hw hq he

end UTMs.Binary14.Reduce

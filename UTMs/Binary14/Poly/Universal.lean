module

public import UTMs.Binary14.Poly.Run
public import UTMs.Binary14.Compact.Measure
public import UTMs.Binary14.Routes.Universal

/-!
# A decision procedure on the fixed fourteen-state tables

The input contains the source tape literally as individual stack
records. It preserves halting and the final scanned bit. Read that
bit either from one run of ones or from the total number of D0
events. The decoders need no information about the simulated program.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open StateTransition Watch
open Result (oddPart oddPart_scale gap)

def finalGap (s k : ℕ) := (4*k+3)*39*2^s + 3

def read (g : ℕ) := decide ((oddPart (g-3) / 156)%2 = 0)

def readD (e : ℕ) := decide ((oddPart (e-1) / 256)%2 = 0)

theorem read_gap (s k : ℕ) : read (finalGap s k) = decide (k%2 = 0) := by
  rw [read,finalGap,Nat.add_sub_cancel,oddPart_scale _ _ (by omega)]
  rw [show (4*k+3)*39/156 = k by omega]

theorem read_events (s k : ℕ) : readD (Compact.totalD s k) = decide (k%2 = 0) := by
  rw [readD,Compact.totalD,Nat.add_sub_cancel,oddPart_scale _ _ (by omega)]
  rw [show (256*k+117)/256 = k by omega]

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

def inputWord := (target M).rules.input 0 (initial M c)

theorem first_bit : (inputWord M c).head? = some true := Compact.Rules.first_bit _ _ _

abbrev start := Binary.input State.L (inputWord M c)

theorem halts_iff : Halts Binary14.step (start M c) ↔ Halts M.step c := by
  have he := (target M).rules.input_correct 0 (initial M c) (by exact Nat.zero_lt_succ _)
  exact he.trans ((packet_simulation M).halts_iff ⟨_,_,load_stores c,rfl⟩)

theorem halts (p : Route) : Halts p.tm.step (start M c) ↔ Halts M.step c :=
  (p.equivalent _).trans (halts_iff M c)

theorem measures (p : Route) {k : ℕ}
    (hk : runFor (target M).rules.tick k (initial M c) = some ⟨3,[]⟩) :
    let s := (target M).rules.scale
    (eval p.tm.step (start M c)).map (fun z => gap z.tape) = Part.some (finalGap s k) ∧
    tally p.tm.step (start M c) = Part.some (Compact.totalD s k) := by
  let T := (target M).rules
  have hq : (initial M c).pos < 4 := Nat.zero_lt_succ _
  obtain ⟨u,hu,hw⟩ := (T.timed 0 (initial M c) hq).advance_many hk
  obtain ⟨z,hz,hg⟩ := hu.finish
  have he : z ∈ eval Binary14.step (start M c) := by
    rw [start,inputWord,Compact.Rules.left_start,reaches_eval hw]
    exact hz
  have htotal := Compact.Rules.input_total hq hk 0 (r := State.C) (.inl rfl)
  rw [variant_C] at htotal
  constructor
  · have hs := p.same_result (start M c).tape id
    refine hs.trans (Part.eq_some_iff.mpr ((Part.mem_map_iff _).mpr ⟨z,he,?_⟩))
    change gap z.tape = finalGap T.scale k
    rw [hg,finalGap,Compact.Rules.cells,Compact.Rules.unitSize,← T.scale_eq]
    simp only [Nat.zero_add,Nat.add_mul,Nat.mul_assoc]
    grind
  · exact (p.same_tally _).trans (htotal.tally_eq he.choose)

/-- Each of the twelve tables preserves divergence and the final bit. -/
theorem universal (p : Route) :
    (eval p.tm.step (start M c)).map (fun z => read (gap z.tape)) =
      (eval M.step c).map (fun d => d.tape.read) ∧
    (tally p.tm.step (start M c)).map readD =
      (eval M.step c).map (fun d => d.tape.read) := by
  by_cases hh : Halts M.step c
  · obtain ⟨d,hd⟩ := Part.dom_iff_mem.mp hh
    obtain ⟨hr,hs⟩ := mem_eval.mp hd
    obtain ⟨t,ht⟩ := runFor_of_reaches hr
    obtain ⟨k,_,hb,hk⟩ := complete M ht hs
    obtain ⟨hg,he⟩ := measures M c p hk
    have hbit : decide (k%2 = 0) = d.tape.read := by simp [hb]
    have hm := congrArg (Part.map read) hg
    rw [Part.map_map,Part.map_some,read_gap,hbit] at hm
    rw [he,Part.map_some,read_events,hbit,Part.eq_some_iff.mpr hd,Part.map_some]
    exact ⟨hm,rfl⟩
  · have hm := mt (halts M c p).mp hh
    have ht := mt (tally_dom p.tm.step (start M c)).mp hm
    constructor
    · exact Part.ext (fun v => iff_of_false (fun h => hm h.choose) (fun h => hh h.choose))
    · exact Part.ext (fun v => iff_of_false (fun h => ht h.choose) (fun h => hh h.choose))

end UTMs.Binary14.Poly

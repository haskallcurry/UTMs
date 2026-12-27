module

public import UTMs.Binary14.Reduce.Program

/-!
# The reduced numerical compiler

Start the exploration with the dummy block and all four broadcast
blocks for every source state. The resulting program is independent
of both binary stacks, the scanned bit and the starting state.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce.Numeric

open List StateTransition
open Compact (target state bias gapSize packetSteps totalD readGap)
open Result (entry initial initial_ready initial_length answer)
open Binary.Letter

variable {Q : Type} (M : Binary.Machine Q) (c : Binary.Config Q)

def fromState (q : Q) : List (Binary.Letter Q) :=
  [broadcast q .header,broadcast q .L,broadcast q .R,broadcast q .trailer]

def seeds := dummy :: M.states.flatMap fromState

def roots := (seeds M).flatMap (fun x => Compact.first (entry x))

abbrev start := state c.tape.read (initial c)

theorem seeds_cover (x : Binary.Letter Q)
    (h : x ∈ Binary.middle c ++ replicate (2 ^ Nat.clog 2 (Binary.middle c).length -
      (Binary.middle c).length) dummy) : x ∈ seeds M := by
  rw [mem_append] at h
  rcases h with h | h
  · apply mem_cons_of_mem _ (mem_flatMap.mpr ⟨c.state,M.covers _,?_⟩)
    simp only [Binary.middle,Binary.cells,mem_append,mem_replicate,mem_singleton] at h
    rcases h with ((rfl|⟨_,rfl⟩)|⟨_,rfl⟩)|rfl <;> simp [fromState]
  · obtain ⟨_,rfl⟩ := mem_replicate.mp h
    exact mem_cons_self

theorem cover : ∀ x ∈ (start c).data, x ∈ roots M := by
  intro x hx
  change x ∈ (initial c).flatMap Compact.first at hx
  obtain ⟨e,he,hh⟩ := mem_flatMap.mp hx
  rw [initial,mem_map] at he
  obtain ⟨w,hw,rfl⟩ := he
  exact mem_flatMap.mpr ⟨w,seeds_cover M c w hw,hh⟩

variable [DecidableEq Q]

def plan := reduce (target M) (roots M)

theorem certified : (plan M).Valid (target M) (roots M) := valid _ _

theorem active : (plan M).Active (target M) (start c) :=
  (certified M).active (Compact.phase_lt _) (cover M c)

def rules := (plan M).rules (target M)

theorem smaller : (rules M).depth ≤ (target M).depth := depth_le _ _

theorem program_le :
    (pairs (rules M).storeWord).length ≤ (pairs (target M).storeWord).length := by
  rw [Compact.Rules.program_cells,Compact.Rules.program_cells]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (smaller M) _)

def offset := bias (2^(rules M).scale) (Compact.letters c)

def word := (plan M).word (target M) (start c) (offset M c)

theorem first_bit : (word M c).head? = some true := Plan.first_bit _ _ _ _

def cells := (plan M).cells (target M) (offset M c) (4*Compact.letters c) (Compact.phase c.tape.read)

theorem word_length : (word M c).length = cells M c := by
  have he : (start c).data.length = 4*(initial c).length :=
    Compact.short_length (Compact.initial_short c)
  rw [word,Plan.word_length,he,cells,Compact.letters_ok]; rfl

variable (r : Route) {w : List Bool} (hw : Compact.Padding.More
    (Binary.input .L (word M c)) (Binary.input .L w))

include hw

theorem halts : Halts r.tm.step (Binary.input .L w) ↔ Halts M.step c := by
  refine ((certified M).binary (offset M c) (active M c) r hw).trans ?_
  exact (Compact.packet_simulation M).halts_iff ⟨_,initial_ready c,rfl⟩

theorem result {t : ℕ} {d : Binary.Config Q} (hr : runFor M.step t c = some d) (hd : M.step d = none) :
    let k := packetSteps (Compact.letters c) t (answer d)
    let s := (rules M).scale
    Observed r w (gapSize s (Compact.letters c) k) (totalD s k) ∧
      readGap (gapSize s (Compact.letters c) k) = answer d := by
  obtain ⟨k,hk,he,hb⟩ := Compact.packet_count (initial_ready c) hr hd
  have hm := (certified M).measures (offset M c) (active M c) r hk hw
  dsimp only [packetSteps]
  rw [Compact.letters_ok,← he,Nat.add_sub_cancel]
  rw [offset,Compact.letters_ok] at hm
  exact ⟨hm,Compact.read_correct ⟨_,initial_length c⟩ rfl he hb⟩

theorem universal :
    (eval r.tm.step (Binary.input .L w)).map (fun z => readGap (Result.gap z.tape)) =
      (eval M.step c).map answer := by
  by_cases hh : Halts M.step c
  · obtain ⟨d,hd⟩ := Part.dom_iff_mem.mp hh
    obtain ⟨hr,he⟩ := mem_eval.mp hd
    obtain ⟨t,ht⟩ := runFor_of_reaches hr
    obtain ⟨hg,hy⟩ := result M c r hw ht he
    have hu := congrArg (Part.map readGap) hg.1
    rw [Part.map_map,Part.map_some,hy] at hu
    rw [Part.eq_some_iff.mpr hd,Part.map_some]; exact hu
  · have hn := mt (halts M c r hw).mp hh
    rw [Part.eq_none_iff'.mpr hn,Part.eq_none_iff'.mpr hh,Part.map_none,Part.map_none]

end UTMs.Binary14.Reduce.Numeric

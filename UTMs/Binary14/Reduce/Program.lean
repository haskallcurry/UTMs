module

public import UTMs.Binary14.Reduce.Search
public import UTMs.Binary14.Compact.Measure
public import UTMs.Binary14.Routes.Universal

/-!
# Compiling the projected queue into the same binary table

The projected program has its own power-of-two scale. The terminal
counter, the number of packets and the output conventions remain
unchanged. All statements allow extra blank cells on the right.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce

open List StateTransition Watch
open Compact (Rules)
open Compact.Padding (More)

def Observed (r : Route) (w : List Bool) (g e : ℕ) :=
  (eval r.tm.step (Binary.input .L w)).map (fun z => Result.gap z.tape) = Part.some g ∧
  tally r.tm.step (Binary.input .L w) = Part.some e

namespace Plan

variable {α : Type} (p : Plan α) (T : Rules α) (c : Counter.Cfg α) (g : ℕ)

/-- Actual finite binary tape before any byte alignment. -/
def word := (p.rules T).input g (p.convert T c)

def cells (n b : ℕ) :=
  2^((p.rules T).depth+1) + g + 5 + (p.rules T).cells*n + b*(2*(p.rules T).unitSize)

theorem word_length : (p.word T c g).length = p.cells T g c.data.length c.pos := by
  rw [word,Rules.input_length,convert,length_map]; rfl

theorem first_bit : (p.word T c g).head? = some true := Rules.first_bit _ _ _

def data (xs : List α) := (p.rules T).packets (xs.map (p.project T))

theorem data_ok (xs : List α) : (p.data T xs).Forms
    (Compact.physical ((xs.map (p.project T)).flatMap (p.rules T).packet)) :=
  Rules.packets_ok _ _

def image := (p.rules T).layoutImage g c.pos (p.data T c.data)

theorem image_ok : (p.image T c g).Forms (p.word T c g) :=
  Rules.layoutImage_ok _ (p.data_ok T _) _ _

theorem image_size {i : Compact.Image} (h : i.Forms (p.word T c g)) :
    i.output.size = (p.cells T g c.data.length c.pos+7)/8 := by
  have hh := congrArg List.length h.output
  rw [Compact.Buffer.unpack_length,length_append,length_replicate,word_length,
    Compact.Buffer.padding] at hh
  omega

variable {p T c} {roots : List α} (h : p.Valid T roots) (hc : p.Active T c)
include h hc

theorem Valid.binary (r : Route) {w : List Bool} (hw : More (Binary.input .L (p.word T c g))
    (Binary.input .L w)) : Halts r.tm.step (Binary.input .L w) ↔ Halts T.tick c := by
  refine (r.equivalent _).trans ?_
  exact (tr_eval_dom (Compact.Padding.respects machine) hw).trans
    (((p.rules T).input_correct _ _ hc.1).trans (h.halts hc))

theorem Valid.end_run {k : ℕ} (hk : runFor T.tick k c = some ⟨3,[]⟩) :
    runFor (p.rules T).tick k (p.convert T c) = some ⟨3,[]⟩ :=
  (h.run hc hk).2

theorem Valid.measures (r : Route) {k : ℕ} (hk : runFor T.tick k c = some ⟨3,[]⟩)
    {w : List Bool} (hw : More (Binary.input .L (p.word T c g)) (Binary.input .L w)) :
    let s := (p.rules T).scale
    Observed r w (g + (4*k+3)*39*2^s + 3) (Compact.totalD s k) := by
  let S := p.rules T
  have hq : (p.convert T c).pos < 4 := hc.1
  have hu := h.end_run hc hk
  obtain ⟨v,hv,hr⟩ := (S.timed g (p.convert T c) hq).advance_many hu
  obtain ⟨z,hz,hg⟩ := hv.finish
  have he : z ∈ eval machine.step (Binary.input .L (p.word T c g)) := by
    rw [word,Rules.left_start,reaches_eval hr]
    exact hz
  have ht := Rules.input_total hq hu g (r := State.C) (.inl rfl)
  rw [variant_C] at ht
  constructor
  · have hh := (r.same_result (Binary.input State.L w).tape id).trans
      (Compact.Padding.same_output machine hw id)
    refine hh.trans (Part.eq_some_iff.mpr ((Part.mem_map_iff _).mpr ⟨z,he,?_⟩))
    change Result.gap z.tape = g+(4*k+3)*39*2^S.scale+3
    rw [hg,Rules.cells,Rules.unitSize,← S.scale_eq]
    grind
  · exact (r.same_tally _).trans ((Compact.Padding.same_count machine hw).trans
      (ht.tally_eq he.choose))

end Plan

end UTMs.Binary14.Reduce

module

public import UTMs.Binary14.Readback.Boundaries

/-!
# Full source traces through the polynomial-time encoding

For any of the twelve tables, a read at step j recovers the source
control state and exact head-relative tape at that step. This applies
to nonterminating runs too. After a halt, observations are undefined.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (r : Route) (c : Binary.Config Q)

def Visible (v : Cursor Q) :=
  observe M r (inputWord M c) v.steps =
    Part.some (v.packets,v.source,jump M v.source v.records v.phase)

theorem visible_zero : Visible M r c (begin c) := by
  have he := sample_eq M r c (load_stores c) (k := 0) (p := false) rfl
  rw [load_size] at he
  exact he

theorem visible_next {v : Cursor Q} {a : Binary.Action Q} (h : v.Valid M c)
    (hv : Visible M r c v) (ha : M.fetch v.source = some a) :
    Visible M r c (v.advance a) := by
  have he : M.step v.source = some (v.advance a).source :=
    by rw [Binary.Machine.step,ha]; rfl
  have hd : direction M v.source.state v.source.tape.read = a.move := by
    change M.table _ _ = _ at ha
    rw [direction,ha]; rfl
  have hm : v.packets + jump M v.source v.records v.phase = (v.advance a).packets := by
    rw [jump_step M he,increment,hd,Cursor.advance,h.sizes,widths_get]
  obtain ⟨w,hw,hl,hr⟩ := (h.next ha).1.packet
  have hs := sample_eq M r c hw hr
  rw [hl] at hs
  rw [Visible,show (v.advance a).steps = v.steps+1 from rfl,observe,hv,Part.bind_some]
  dsimp only
  rw [hm,hs]

theorem visible (fuel : ℕ) : Visible M r c (cursor M c fuel) := by
  suffices ∀ v, Cursor.Valid M c v → Visible M r c v → Visible M r c (follow M fuel v) from
    this _ (Cursor.load_valid M c) (visible_zero M r c)
  induction fuel with
  | zero => intro v _ hv; exact hv
  | succ n ih =>
    intro v h hv
    rw [follow]
    cases ha : M.fetch v.source with
    | none => exact hv
    | some a => exact ih _ (h.next ha).1 (visible_next M r c h hv ha)

theorem past {v : Cursor Q} (hv : Visible M r c v) (h : v.Valid M c)
    (hs : M.step v.source = none) {j : ℕ} (hj : v.steps < j) :
    observe M r (inputWord M c) j = Part.none := by
  induction j, hj using Nat.le_induction with
  | base =>
    obtain ⟨w,_,hl,hr⟩ := h.packet
    rw [observe,hv,Part.bind_some]
    apply sample_none
    dsimp only
    rw [runFor_add,hr,Option.bind_some,← hl,counted_end M hs]
  | succ j _ ih => rw [observe,ih,Part.bind_none]

/-- At every defined source step the sample gives the entire
configuration, including represented blank cells on either side. -/
theorem full_trace (j : ℕ) :
    (observe M r (inputWord M c) j).map (fun z => z.2.1) = Part.ofOption (runFor M.step j c) := by
  let v := cursor M c j
  have hv : Visible M r c v := visible M r c j
  obtain ⟨h,hl,hs⟩ := cursor_valid M c j
  change v.Valid M c at h
  change v.steps ≤ j at hl
  rcases hl.eq_or_lt with he|he
  · rw [← he,hv,h.source]; rfl
  · have hh : M.step v.source = none := by
      rw [Binary.Machine.step,hs.resolve_left he.ne]; rfl
    rw [past M r c hv h hh he,Part.map_none]
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le he
    change j = v.steps+1+u at hu
    rw [hu,runFor_add,runFor_add,h.source,Option.bind_some,runFor,hh]
    rfl

theorem checkpoint_next (fuel n : ℕ) (h : run M c fuel = .running n) :
    ∃ k d s, observe M r (inputWord M c) (fuel+1) = Part.some (k,d,s) ∧ n = k*period M := by
  let v := cursor M c fuel
  obtain ⟨hv,_,hs⟩ := cursor_valid M c fuel
  change v.Valid M c at hv
  change v.steps = fuel ∨ M.fetch v.source = none at hs
  unfold run at h
  dsimp only at h
  cases ha : M.fetch v.source with
  | none => rw [ha] at h; cases h
  | some a =>
    rw [ha] at h
    cases h
    have ht := hs.resolve_right (by rw [ha]; exact Option.some_ne_none _)
    have he := visible_next M r c hv (visible M r c fuel) ha
    rw [Visible,show (v.advance a).steps = fuel+1 by rw [← ht]; rfl] at he
    exact ⟨_,_,_,he,rfl⟩

end UTMs.Binary14.Poly

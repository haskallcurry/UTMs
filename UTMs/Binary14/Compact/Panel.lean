module

public import UTMs.Binary14.Compact.Signals

/-!
# One control panel

Each group reads u rows. Seven groups print lookup regions, with
controls in between. The last group corrects the length. The complete
panel uses exactly 200h append commands.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List

theorem build_list (js : List ℕ) (p f v : ℕ → Bits) (a : ℕ → ℕ)
    (h : ∀ i ∈ js, Build (p i) (f i) (v i) (a i)) :
    Build (js.flatMap p) (js.flatMap f) (js.flatMap v) (js.map a).sum := by
  induction js with
  | nil => exact .nil
  | cons j js ih =>
    rw [map_cons, sum_cons]
    exact (h j mem_cons_self).append (ih (fun i hi => h i (mem_cons_of_mem _ hi)))

namespace Rules

variable {α : Type} (T : Rules α)

def groupProg (g : ℕ) :=
  if g < 7 then T.group g (T.controls g) else T.lastGroup (T.controls g)

def groupOut (x : α) (g : ℕ) :=
  if g < 7 then T.headOut x g ++ T.region g else T.headOut x g

def groupCost (g : ℕ) :=
  leadCost g*T.h + (if g < 7 then T.ink g * 16 * T.u else 0)

def panelProg := (range 8).flatMap T.groupProg

def raw (x : α) := (range 8).flatMap (T.groupOut x)

theorem one_group {f : ℕ → Bits} (hf : ∀ i, T.Row (f i)) {x : α} {g : ℕ} (hg : g < 8)
    (hs : T.Signals g x (f (T.u*g))) :
    Build (T.groupProg g) (rows f (T.u*g) T.u) (T.groupOut x g) (T.groupCost g) := by
  have hf' (i : ℕ) := hf (T.u*g+i)
  have hc := T.controls_ok x hg
  rw [rows_shift, groupProg, groupOut, groupCost]
  split
  · exact T.group_ok hf' (by assumption) hs hc
  · have : g = 7 := by omega
    subst g
    exact T.lastGroup_ok hf' hs hc

theorem h_formula : T.h = 128*(T.s*T.u) := by
  rw [h, width, show 128 = 4*32 by decide]; ac_rfl

theorem panel_price : ((range 8).map T.groupCost).sum = 200*T.h := by
  rw [show range 8 = [0,1,2,3,4,5,6,7] by decide]
  simp only [map_cons, map_nil, sum_cons, sum_nil, groupCost, show 0 < 7 by decide,
    show 1 < 7 by decide, show 2 < 7 by decide, show 3 < 7 by decide, show 4 < 7 by decide,
    show 5 < 7 by decide, show 6 < 7 by decide, lt_self_iff_false, ↓reduceIte]
  have hlt : ∀ i : ℕ, T.ink i * 16 * T.u =
      (if i < 3 then 576 else 560) * (T.s*T.u) := by
    intro i
    rw [ink, fill, Nat.mul_assoc, Nat.mul_comm 16, ← Nat.mul_assoc, Nat.mul_comm _ 16]
    split <;> simp only [← Nat.add_mul, ← Nat.mul_assoc]
  change 32*T.h + _ + (20*T.h + _ + (11*T.h + _ + (35*T.h + _ + (6*T.h + _ +
    (25*T.h + _ + (35*T.h + _ + (5*T.h + 0 + 0))))))) = _
  simp only [hlt, show 0 < 3 by decide, show 1 < 3 by decide, show 2 < 3 by decide,
    lt_self_iff_false, show ¬4 < 3 by decide, show ¬5 < 3 by decide,
    show ¬6 < 3 by decide, ↓reduceIte]
  have := T.h_formula
  omega

theorem panel_ok {x : α} {w : Bits} (hw : T.Panel x w) :
    Build T.panelProg w (T.raw x) (200*T.h) := by
  obtain ⟨f, hf, hs, rfl⟩ := hw
  have hh (g : ℕ) (hg : g ∈ range 8) := T.one_group hf (mem_range.mp hg) (hs g (mem_range.mp hg))
  have h := build_list _ T.groupProg _ _ _ hh
  rw [panel_price, show range 8 = range' 0 8 by decide, rows_blocks, Nat.mul_zero,
    show T.u*8 = T.r by rw [Nat.mul_comm, r]] at h
  exact h

end Rules

end UTMs.Binary14.Compact

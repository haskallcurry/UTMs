module

public import UTMs.Binary14.Dense.Signal

/-!
# The panel program

Each of the first seven groups reads some signals, emits a fixed run,
then prints a complete strip from the zero interval. The last group
reads the complementary address and adjusts the length and price.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact

namespace Shape

variable (S : Shape)

theorem charges : ((range 8).map S.charge).sum = 4*S.d+160*S.h := by
  change 2*S.d+28*S.h + (20*S.h + (11*S.h + (35*S.h + (6*S.h + (25*S.h +
    (35*S.h + (2*S.d+0))))))) = _
  omega

theorem fillers : ((range 8).map (fun g => (S.fill g).cost)).sum + S.ink + 4*S.d = 12*S.h := by
  change 2*S.early+(4*S.f-S.d-S.early) + (0 + (0 + (0 + (0 + (0 + (0 +
    (2*S.late+S.after+0))))))) + _ + _ = _
  have := S.early_le
  have := S.late_eq
  have := S.after_eq
  rw [h]
  omega

end Shape

namespace Book

variable (B : Book)

def blocks (g : ℕ) := if g < 7 then B.print g else []

def group (g : ℕ) :=
  scan B.shape.n (B.shape.controls g) ++
    ((B.shape.fill g).cmd ++ (B.blocks g).flatMap Stroke.cmd) ++ idle B.last

def out (y : Mark) (g : ℕ) :=
  B.shape.head y g ++ (if g < 7 then B.strip g else [])

def cost (g : ℕ) :=
  B.shape.charge g + ((B.shape.fill g).cost + (if g < 7 then 4*B.shape.h+B.ink g else 0))

def panelProg := (range 8).flatMap B.group

def raw (y : Mark) := (range 8).flatMap (B.out y)

def program := idle B.shape.before ++ B.panelProg ++ idle (5*B.shape.h)

def packet (y : Mark) :=
  replicate B.shape.before false ++ B.shape.initial y ++ replicate (5*B.shape.h) false

theorem price : ((range 8).map B.cost).sum = 200*B.shape.h := by
  have hs : ((range 8).map (fun g => if g < 7 then 4*B.shape.h+B.ink g else 0)).sum =
      28*B.shape.h+B.shape.ink := by
    rw [sum_range_succ,ite_eq_right (lt_irrefl 7),Nat.add_zero]
    have he : (range 7).map (fun g => if g < 7 then 4*B.shape.h+B.ink g else 0) =
        (range 7).map (fun g => 4*B.shape.h+B.ink g) :=
      map_congr_left (fun g hg => ite_eq_left (mem_range.mp hg))
    rw [he,sum_map_add]
    change 4*B.shape.h + (4*B.shape.h + (4*B.shape.h + (4*B.shape.h + (4*B.shape.h +
      (4*B.shape.h + (4*B.shape.h+0)))))) + B.shape.ink = _
    omega
  unfold cost
  rw [sum_map_add,sum_map_add,hs,Shape.charges]
  have := B.shape.fillers
  omega

variable {B} (hf : B.Fits)
include hf

theorem Fits.printer (g : ℕ) :
    Build ((B.blocks g).flatMap Stroke.cmd) (replicate (B.shape.jobs g) false)
      (if g < 7 then B.strip g else []) (if g < 7 then 4*B.shape.h+B.ink g else 0) := by
  rw [blocks]
  split
  · rename_i h
    have hh := Stroke.print (B.print g)
    rw [printed,hf.price,B.print_length h] at hh
    exact hh
  · rename_i h
    rw [Shape.jobs,ite_eq_right h]
    exact .nil

theorem Fits.read_group {y : Mark} {g : ℕ} {w : Bits} (hw : B.shape.Group y g w) :
    Build (B.group g) w (B.out y g) (B.cost g) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hw
  have h := ((B.shape.controls_ok y g u hu).append
    (((B.shape.fill g).ok false).append (hf.printer g))).append (skip v)
  rw [hv,append_nil,Nat.add_zero,← append_assoc _ ((B.shape.fill g).reply false)] at h
  rw [group,out,cost,replicate_add]
  exact h

theorem Fits.read_panel {y : Mark} {w : Bits} (hw : B.shape.Panel y w) :
    Build B.panelProg w (B.raw y) (200*B.shape.h) := by
  obtain ⟨f,hf',rfl⟩ := hw
  rw [← B.price]
  exact build_list _ _ _ _ _ (fun g hg => hf.read_group (hf' g (mem_range.mp hg)))

end Book

end UTMs.Binary14.Dense

module

public import UTMs.Binary14.Motion.Halt

/-!
# Computing the statistics of lookup regions

The signals in a row are short. All the long constant runs around
them are processed by arithmetic on their lengths, and the result for
each of the seven lookup regions can be reused for all packets.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open List
open Compact (physical physical_append physical_length physical_zeros physical_ones
  pulse wake tile coded Rules)

namespace Stats

def logical (w : Bits) := ofBits (physical w)

theorem logical_app (u v : Bits) : logical (u ++ v) = logical u ++ logical v := by
  rw [logical,physical_append,ofBits_append]; rfl

theorem logical_join {α : Type} (f : α → Stats) (g : α → Bits) (h : ∀ i, f i = logical (g i))
    (xs : List α) : join f xs = logical (xs.flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x _ ih => rw [flatMap_cons, logical_app, join, h, ih]

def blanks (n : ℕ) := repeated n (ofBits (unit true))
def solid (n : ℕ) := repeated (2*n) (ofBits (unit false))

theorem blanks_ok (n : ℕ) : blanks n = logical (replicate n false) := by
  rw [logical, physical_zeros, ofBits_copies, blanks]

theorem solid_ok (n : ℕ) : solid n = logical (replicate n true) := by
  rw [logical, physical_ones, ofBits_copies, solid]

def wave (w : ℕ) (b : Bool) := if b then blanks (2*w) else solid w

theorem wave_ok (w : ℕ) (b : Bool) : wave w b = logical (pulse w b) := by
  cases b
  · exact solid_ok _
  · exact blanks_ok _

def scan (k w x : ℕ) (f : Bool) : Stats :=
  match k with
  | 0 => wave w f
  | k+1 => wave (2^k*w) (Compact.bit k x f) ++ scan k w (x%2^k) f

theorem scan_ok (k w x : ℕ) (f : Bool) : scan k w x f = logical (wake k w x f) := by
  induction k generalizing x with
  | zero => exact wave_ok _ _
  | succ k ih => rw [scan, wake, logical_app, wave_ok, ih]

def line (s a : ℕ) (xs : Bits) := logical (coded xs) ++ solid a ++ blanks (30*s-a)

theorem line_ok (s a : ℕ) (xs : Bits) : line s a xs = logical (tile s a xs) := by
  rw [line, tile, logical_app, logical_app, solid_ok, blanks_ok]

end Stats

open Stats (logical logical_app logical_join)

variable {α : Type} (T : Rules α)

def area (l : ℕ) :=
  Stats.join (fun i => Stats.line T.s (T.fill l) (T.bits l i)) (range' 0 (2*T.r))

theorem area_ok (l : ℕ) : area T l = logical (T.region l) :=
  logical_join _ _ (fun _ => Stats.line_ok _ _ _) _

def signals (x : α) (i : ℕ) :=
  Stats.wave (Compact.weight i*T.h) (Compact.ctl (T.move x) i) ++
    Stats.blanks (Compact.space i*T.h)

theorem signals_ok (x : α) (i : ℕ) : signals T x i = logical (T.response x i) := by
  rw [signals, Rules.response, logical_app, Stats.wave_ok, Stats.blanks_ok]

def head (x : α) (g : ℕ) : Stats :=
  match g with
  | 0 => Stats.scan T.k T.width (T.number x) false ++ signals T x 0
  | 1 => signals T x 1
  | 2 => signals T x 2
  | 3 => signals T x 3 ++ signals T x 4
  | 4 => signals T x 5
  | 5 => signals T x 6
  | 6 => signals T x 7
  | _ => Stats.blanks T.h ++ Stats.scan T.k T.width (T.number x) true

theorem head_ok (x : α) (g : ℕ) : head T x g = logical (T.headOut x g) := by
  match g with
  | 0 => rw [head,Rules.headOut,logical_app,Stats.scan_ok,signals_ok]
  | 1 => exact signals_ok T _ 1
  | 2 => exact signals_ok T _ 2
  | 3 => rw [head,Rules.headOut,logical_app,signals_ok,signals_ok]
  | 4 => exact signals_ok T _ 5
  | 5 => exact signals_ok T _ 6
  | 6 => exact signals_ok T _ 7
  | _+7 => rw [head,Rules.headOut,logical_app,Stats.blanks_ok,Stats.scan_ok] <;> omega

def cache := (range 7).map (area T)

def group (areas : List Stats) (x : α) (g : ℕ) :=
  if g < 7 then head T x g ++ areas[g]?.getD Stats.nil else head T x g

theorem group_ok (x : α) (g : ℕ) : group T (cache T) x g = logical (T.groupOut x g) := by
  rw [group, Rules.groupOut]
  split
  · rename_i h
    rw [logical_app, head_ok, cache, getElem?_map, getElem?_range h, Option.map_some,
      Option.getD_some, area_ok]
  · exact head_ok _ _ _

def writeStats (areas : List Stats) (x : α) := Stats.join (group T areas x) (range 8)

theorem writeStats_ok (x : α) : writeStats T (cache T) x = logical (T.raw x) :=
  logical_join _ _ (group_ok T x) _

end UTMs.Binary14.Motion

module

public import UTMs.Binary14.Dense.Frame
public import UTMs.Binary14.Motion.Signals
public import UTMs.Binary14.Motion.Initial

/-!
# Exact timing statistics for the dense layout

A strip is a constant list of strokes. Count its physical zeros, ones
and ordered pairs just once. The two address pulses and controls must
also be counted in their original order for each parent.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact
open Motion (Stats)
open Motion.Stats (logical logical_app)

def Stroke.stats (s : Stroke) := Stats.solid s.high ++ Stats.blanks s.low

theorem Stroke.stats_ok (s : Stroke) : s.stats = logical s.bits := by
  rw [stats,bits,logical_app,Stats.solid_ok,Stats.blanks_ok]

def Stroke.combine (ps : List Stroke) (t : Stats) :=
  ps.foldl (fun u s => u ++ s.stats) t

theorem Stroke.combine_ok (ps : List Stroke) (t : Stats) :
    combine ps t = t ++ logical (text ps) := by
  induction ps generalizing t with
  | nil => exact (Stats.app_nil _).symm
  | cons s ps ih =>
    rw [combine,foldl_cons,← combine,ih,text,text,flatMap_cons,logical_app,stats_ok,Stats.assoc]

namespace Shape

variable (S : Shape)

def signalStats (y : Mark) (i : ℕ) :=
  Stats.wave (weight i*S.h) (ctl y.shift i) ++ Stats.blanks (space i*S.h)

theorem signalStats_ok (y : Mark) (i : ℕ) : S.signalStats y i = logical (S.response y i) := by
  rw [signalStats,response,op,Stroke.reply,logical_app,Stats.wave_ok,Stats.blanks_ok]

def controlStats (y : Mark) (g : ℕ) :=
  match g with
  | 0 => Stats.scan S.k 1 y.number false ++ S.signalStats y 0
  | 1 => S.signalStats y 1
  | 2 => S.signalStats y 2
  | 3 => S.signalStats y 3 ++ S.signalStats y 4
  | 4 => S.signalStats y 5
  | 5 => S.signalStats y 6
  | 7 => Stats.scan S.k 1 y.number true
  | _ => S.signalStats y 7

theorem controlStats_ok (y : Mark) (g : ℕ) : S.controlStats y g = logical (S.reply y g) := by
  match g with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 =>
    simp only [controlStats,reply,logical_app,Stats.scan_ok,signalStats_ok]

def score (areas : ℕ → Stats) (y : Mark) :=
  Stats.join (fun g => S.controlStats y g ++ (S.fill g).stats ++ areas g) (range 8)

end Shape

namespace Book

variable (B : Book)

def areas := memo 8 fun g => Stroke.combine (B.blocks g) Stats.nil

theorem areas_ok (g : ℕ) :
    B.areas.get g = logical (if g < 7 then B.strip g else []) := by
  rw [areas,memo_eq,Stroke.combine_ok,Stats.nil_app,blocks]
  split
  · rw [printed]
  · rfl

theorem score_ok (y : Mark) : B.shape.score B.areas.get y = logical (B.raw y) := by
  apply Stats.logical_join
  intro g
  rw [out,Shape.head,logical_app,logical_app,Shape.controlStats_ok,Stroke.stats_ok,areas_ok]

end Book

end UTMs.Binary14.Dense

module

public import UTMs.Binary14.Reduce.Run
public import UTMs.Binary14.Motion.Run
public import UTMs.Binary14.Poly.Packets

/-!
# Caching instructions for a long run

Store the four output rows and the shift for each retained class in
arrays. Timing needs one extra record per class. These caches preserve
the entire reduced rule table, even away from reachable inputs.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce

open List Motion
open Compact (Rules)

namespace Cache

variable {n : ℕ}

def table (S : Rules (Fin n)) : Rules (Fin n) :=
  let steps := Array.ofFn S.move
  let outputs := Array.ofFn fun x : Fin n =>
    Array.ofFn fun q : Fin 4 => Array.ofFn fun i : Fin 2 => S.write x q i
  { S with
    move x := steps[x.val]'(by simp [steps,x.isLt])
    write x q i :=
      let row := outputs[x.val]'(by simp [outputs,x.isLt])
      match row[q]?.bind (fun v => v[i]?) with
      | some y => y
      | none => S.write x q i }

theorem table_eq (S : Rules (Fin n)) : table S = S := by
  unfold table
  dsimp only
  congr
  · funext x
    simp [Array.getElem_ofFn]
  · funext x q i
    by_cases h : q < 4 <;> by_cases k : i < 2 <;> simp [h,k]

end Cache

namespace Plan

variable {α : Type} (p : Plan α) (T : Rules α)

theorem outside (j : ℕ) (h : (p.rules T).size ≤ j) :
    (p.rules T).label j = none :=
  dite_eq_right (Nat.not_lt.mpr h)

theorem build_ok : Columns.build (p.rules T) = cache (p.rules T) := by
  unfold Columns.build cache
  apply map_congr_left
  intro i _
  rw [area_count,Columns.population_ok _ _ (p.outside T)]

def scores (timed : Bool) : Array Stats :=
  if timed then
    let S := p.rules T
    let areas := Columns.build S
    Array.ofFn (writeStats S areas)
  else #[]

def score (a : Array Stats) (x : p.Label) := a[x.val]?.getD Stats.nil

theorem score_ok (timed : Bool) (ht : timed = true) :
    ∀ x, p.score (p.scores T timed) x = Stats.ofBits (Compact.physical ((p.rules T).raw x)) := by
  intro x
  simp only [score,scores,ht,↓reduceIte,Array.getElem?_ofFn,dite_eq_left x.isLt,
    Option.getD_some,build_ok]
  exact writeStats_ok _ _

end Plan

end UTMs.Binary14.Reduce

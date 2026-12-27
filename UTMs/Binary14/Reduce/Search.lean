module

public import UTMs.Binary14.Reduce.Simulation
public import Std.Data.HashMap.Basic

/-!
# Search for a smaller four-position table

Explore only descendants of the allowed initial labels. Begin with
one class. Refine each class by the shift and the ordered classes of
the outputs at all four counter positions. The search uses arrays
and a hash map. Only the finite check enters the proof.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce

open List
open Compact (Rules)

namespace Search

structure Node where
  id : ℕ
  shift : ℕ
  children : List ℕ

variable {α : Type} (T : Rules α) (roots : List α)

def graph : Array Node := Id.run do
  let mut seen := Array.replicate T.size false
  let mut todo := #[]
  for x in roots do
    let i := T.number x
    unless seen[i]! do
      seen := seen.set! i true
      todo := todo.push x
  let mut result := #[]
  for i in [:T.size] do
    let some x := todo[i]? | break
    let mut ids := #[]
    for q in [:4] do
      for z in T.out x q do
        let j := T.number z
        ids := ids.push j
        unless seen[j]! do
          seen := seen.set! j true
          todo := todo.push z
    result := result.push ⟨T.number x,(T.move x).code,ids.toList⟩
  return result

structure Blocks where
  colors : Array ℕ
  names : Array ℕ

def refine (g : Array Node) (colors : Array ℕ) : Blocks := Id.run do
  let mut table : Std.HashMap (List ℕ) ℕ := {}
  let mut next := Array.replicate colors.size 0
  let mut names := #[]
  for v in g do
    let key := v.shift :: v.children.map (fun j => colors[j]!)
    let mut k := table.getD key 0
    if k == 0 then
      names := names.push v.id
      k := names.size
      table := table.insert key k
    next := next.set! v.id k
  return ⟨next,names⟩

def shrink (g : Array Node) (n : ℕ) : Blocks := Id.run do
  let mut b : Blocks := ⟨Array.replicate n 0,#[]⟩
  for _ in [:g.size] do
    let next := refine g b.colors
    let stable := b.names.size == next.names.size
    b := next
    if stable then break
  return b

variable [Inhabited α]

def propose : Plan α :=
  let b := shrink (graph T roots) T.size
  ⟨b.names.size-1,fun i => b.colors[i]?.getD 0,
    fun k => (b.names[k]?.bind T.label).getD default⟩

end Search

variable {α : Type} [Inhabited α] (T : Rules α) (roots : List α)

/-- The original table is used if the certificate is invalid. -/
def reduce := (Search.propose T roots).choose T roots

theorem valid : (reduce T roots).Valid T roots := Plan.choose_valid _ _ _

theorem size_le : ((reduce T roots).rules T).size ≤ T.size := Plan.choose_size _ _ _

theorem depth_le : ((reduce T roots).rules T).depth ≤ T.depth := by
  let S := (reduce T roots).rules T
  have hr : S.rank ≤ T.rank :=
    Nat.clog_mono_right 2 (Nat.div_le_div_right (Nat.add_le_add_right (size_le T roots) _))
  have hk : S.k ≤ T.k := Nat.add_le_add_left hr 3
  have he : S.exp ≤ T.exp := Nat.clog_mono_right 2 (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 hk) 11)
  change 8+(8+S.rank+S.exp) ≤ 8+(8+T.rank+T.exp)
  omega

end UTMs.Binary14.Reduce

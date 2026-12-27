module

public import UTMs.Binary14.Solo.Scans

/-!
# Running the selection loop

The base contains the largest power of four below n, with a single
clock record for n = 1. Its growth at equality is detected from the
final extra count, without a separate length track.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List Parity
open Poly (Value stack other)

def depth (n : ℕ) := Nat.log 4 (n-1)
def base (n : ℕ) := 4^depth n

theorem base_lower {n : ℕ} (hn : 0 < n) : base n ≤ n := by
  have := Nat.pow_log_le_add_one 4 (n-1)
  unfold base depth
  omega

theorem base_upper (n : ℕ) : n ≤ 4*base n := by
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 4) (n-1)
  rw [Nat.pow_succ'] at this
  unfold base depth
  omega

theorem base_next {n : ℕ} (hn : 0 < n) :
    base (n+1) = if n = 4*base n then n else base n := by
  have hl := base_lower hn
  have hu := base_upper n
  unfold base depth
  rw [Nat.add_sub_cancel]
  split
  · rename_i he
    rw [← Nat.pow_succ'] at he
    conv => lhs; arg 2; rw [he,Nat.log_pow (by decide)]
    exact he.symm
  · rename_i he
    unfold base depth at hu hl
    rw [Nat.log_eq_of_pow_le_of_lt_pow hl (by rw [Nat.pow_succ']; omega)]

def rest (xs : List Item) := Poly.remaining (view xs)

theorem stored_values {Q : Type} (a : Binary.Action Q) (xs : List Item) :
    values (store a xs) = Value.bit (other a.move) a.write :: rest xs := by
  simp [values,store,fresh,rest,Poly.remaining,Poly.content,view,Function.comp_def,Item.used]

theorem stored_base {Q : Type} (a : Binary.Action Q) (xs : List Item) :
    marks Prod.snd (store a xs) = marks Item.base xs := by
  rw [store,marks_cons]
  simp [marks,Function.comp_def,fresh,Item.used]

theorem promote_base (xs : List Item) (b : Bool) :
    marks Item.base (xs.map (Item.promote b)) = if b then xs.length else marks Item.base xs := by
  cases b <;> simp [marks,Function.comp_def,Item.promote,map_const']

theorem promote_view (xs : List Item) (b : Bool) :
    view (xs.map (Item.promote b)) = view xs := by
  rw [view,map_map]
  rfl

structure Selected (d : Dir) (w : List Value) (xs : List Item) : Prop where
  length : xs.length = w.length
  base : marks Item.base xs = Solo.base (w.length+1)
  bit : marks Item.bit xs = ((stack d w).headD false).toNat
  tail : stack d (rest xs) = (stack d w).tail
  other : stack (Poly.other d) (rest xs) = stack (Poly.other d) w

variable {xs : List Item} {d : Dir} {w : List Value} {k : ℕ}

theorem promote (r : Ready d w (base w.length) 0 xs) (hw : 0 < w.length) :
    Selected d w ((inspectRow xs).map (Item.promote (decide (w.length = 4*base w.length)))) := by
  obtain ⟨hb,ht,ho⟩ := r.selected
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [length_map,size_inspect,r.length]
  · rw [promote_base,inspect_base,r.base,size_inspect,r.length,base_next hw]
    simp
  · rw [← view_bit,promote_view,view_bit,hb]
  · rw [rest,promote_view]; exact ht
  · rw [rest,promote_view]; exact ho

variable {Q : Type} [DecidableEq Q] {M : Binary.Machine Q}
    {q : Q} {b : Bool} {a : Binary.Action Q}

theorem loop (ha : M.table q b = some a) (r : Ready a.move w (base w.length) k xs)
    (hw : 0 < w.length) :
    ∃ ys, Selected a.move w ys ∧
      (machine M).Sends ⟨q,b,.pick⟩ xs ⟨q,b,.pop⟩ ys
        (cost k w.length (marks Item.pick xs) (marks Item.extra xs)) := by
  induction k generalizing xs with
  | zero => exact ⟨_,promote r hw,last ha r⟩
  | succ k ih =>
    obtain ⟨ys,hy,hs⟩ := ih r.advance
    rw [reduce_pick,size_count] at hs
    exact ⟨ys,hy,(round ha r).trans hs⟩

end UTMs.Binary14.Solo

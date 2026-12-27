module

public import UTMs.Binary14.Solo.Selection

/-!
# The clock invariant

Keep a fixed base of h records while n stays in [h,4h]. When n = 4h
the step promotes all old records into the next base before adding
the new record. The next step therefore starts with h or 4h clock marks.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List Parity
open Poly (Value stack)

structure Ready (d : Dir) (w : List Value) (h k : ℕ) (xs : List Item) : Prop where
  data : Poly.content (view xs) = w
  first : Poly.First d (view xs)
  pick : marks Item.pick xs ≤ 4*4^k
  extra : marks Item.extra xs ≤ 3*4^k
  full : marks Item.extra xs = 3*4^k ↔ w.length = 4*h
  base : marks Item.base xs = h
  clock : marks Item.clock xs = 4^k

def values (us : Memory) := us.map Prod.fst

theorem view_init (d : Dir) (us : Memory) :
    view (us.map (init d)) = (values us).map (Poly.init d) := by
  simp only [view,values,map_map]
  rfl

theorem view_pick (xs : List Item) :
    marks Poly.Record.pick (view xs) = marks Item.pick xs := by
  rw [marks,view,map_map]
  rfl

theorem view_bit (xs : List Item) :
    marks Poly.picked (view xs) = marks Item.bit xs := by
  rw [marks,view,map_map]
  rfl

theorem initial_pick (d : Dir) (us : Memory) :
    marks Item.pick (us.map (init d)) = (stack d (values us)).length := by
  rw [← view_pick,view_init,Poly.initial_pick]

theorem initial_extra (d : Dir) (us : Memory) :
    marks Item.extra (us.map (init d)) + marks Prod.snd us = us.length := by
  induction us with
  | nil => rfl
  | cons x us ih =>
    rw [map_cons,marks_cons,marks_cons,length_cons]
    rcases x with ⟨v,_|_⟩ <;> simp [Item.extra,init] <;> omega

theorem ready (d : Dir) (us : Memory) (k : ℕ) (hb : marks Prod.snd us = 4^k)
    (hu : us.length ≤ 4*4^k) : Ready d (values us) (4^k) k (us.map (init d)) := by
  have he := initial_extra d us
  rw [hb] at he
  refine ⟨?_,?_,?_,by omega,?_,?_,?_⟩
  · rw [view_init]
    simp [Poly.content,Function.comp_def,Poly.init]
  · rw [view_init]
    exact Poly.initial_first _ _
  · have := Poly.marks_le Item.pick (us.map (init d))
    rw [length_map] at this
    omega
  · rw [values,length_map]; omega
  · rw [marks,map_map]; exact hb
  · simpa [marks,Function.comp_def,Item.clock,init] using hb

variable {xs : List Item} {d : Dir} {w : List Value} {h k : ℕ}

theorem Ready.length (r : Ready d w h k xs) : xs.length = w.length := by
  rw [← r.data,Poly.content,view,length_map,length_map]

theorem Ready.advance (r : Ready d w h (k+1) xs) : Ready d w h k (reduceRow xs) := by
  obtain ⟨hd,hf,hp,hs,hb,hm,ht⟩ := r
  rw [Nat.pow_succ] at hp hs hb ht
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [reduce_view,same_data,hd]
  · rw [reduce_view]; exact first_kept xs hf
  · rw [reduce_pick]; omega
  · rw [size_count]; omega
  · rw [size_count,← hb]; omega
  · rw [reduce_base,hm]
  · rw [reduce_clock,ht]; omega

theorem Ready.promote (r : Ready d w h 0 xs) :
    decide (marks Item.extra (inspectRow xs)%4 = 3) = decide (w.length = 4*h) := by
  have hs : marks Item.extra xs ≤ 3 := r.extra
  apply decide_eq_decide.mpr
  rw [extra_count,← r.full,Nat.pow_zero,Nat.mul_one,Nat.mod_eq_of_lt (by omega)]

theorem Ready.selected (r : Ready d w h 0 xs) :
    let ys := inspectRow xs
    marks Item.bit ys = ((stack d w).headD false).toNat ∧
    stack d (Poly.remaining (view ys)) = (stack d w).tail ∧
    stack (Poly.other d) (Poly.remaining (view ys)) = stack (Poly.other d) w := by
  have hp : marks Item.pick xs ≤ 4 := r.pick
  have he := (first_kept xs r.first).selected (by rw [view_pick,pick_count]; omega)
  rw [view_bit,same_data,r.data] at he
  exact he

end UTMs.Binary14.Solo

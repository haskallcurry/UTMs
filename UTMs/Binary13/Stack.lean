module

public import UTMs.Binary13.Entry
public import UTMs.Binary14.Solo.Run

/-!
# Reusing the two stacks of the four-pass controller

The selection invariant and the proof of the stack update are
independent of how a scan is implemented. Here the two parity scans
supply each of the five kinds of transition used in that proof.
-/

@[expose] public section

namespace UTMs.Binary13.Stack

open List Binary14 Binary14.Solo Binary14.Parity

variable {Q : Type} {M : Binary.Machine Q}

abbrev Hardware (M : Binary.Machine Q) := Modulo.Hardware (Solo.machine M)

variable (D : Hardware M) {q : Q} {b : Bool} {a : Binary.Action Q}
  {xs : List Item} {w : List Poly.Value} {h k : ℕ}

theorem inspect (ha : M.table q b = some a) (xs : List Item) :
    Modulo.Sends D ⟨q,b,.pick⟩ xs
      ⟨q,b,if marks Item.clock xs % 4 = 1 then .promote else .count⟩ (inspectRow xs) := by
  have hp : Modulo.Sends D ⟨q,b,.pick⟩ xs ⟨q,b,.check⟩ (choose xs) := by
    apply Modulo.one
    · simp [Solo.machine,Solo.stop,ha]
    · rfl
  have hc : Modulo.Sends D ⟨q,b,.check⟩ (choose xs)
      ⟨q,b,if marks Item.clock (choose xs) % 4 = 1 then .promote else .count⟩
      (Solo.tick (choose xs)) := Modulo.one D rfl rfl
  rw [choose_clock] at hc
  exact hp.trans hc

theorem loop (ha : M.table q b = some a) (r : Ready a.move w (base w.length) k xs)
    (hw : 0 < w.length) :
    ∃ ys, Selected a.move w ys ∧ Modulo.Sends D ⟨q,b,.pick⟩ xs ⟨q,b,.pop⟩ ys := by
  induction k generalizing xs with
  | zero =>
    have h₁ := inspect D ha xs
    rw [r.clock,Nat.pow_zero,ite_eq_left (by decide)] at h₁
    have h₂ : Modulo.Sends D ⟨q,b,.promote⟩ (inspectRow xs) ⟨q,b,.pop⟩
        ((inspectRow xs).map (Item.promote (decide (marks Item.extra (inspectRow xs)%4 = 3)))) := by
      apply Modulo.one D rfl
      change (Control.mk q b .pop, sweep Item.extra (fun x _ =>
        Item.promote (decide (marks Item.extra (inspectRow xs)%4 = 3)) x) (inspectRow xs)) = _
      rw [constant]
    rw [r.promote] at h₂
    exact ⟨_,Solo.promote r hw,h₁.trans h₂⟩
  | succ k ih =>
    obtain ⟨ys,hy,h₃⟩ := ih r.advance
    have h₁ := inspect D ha xs
    have hz : 4^(k+1)%4 ≠ 1 := by rw [Nat.pow_succ]; omega
    rw [r.clock,ite_eq_right hz] at h₁
    have h₂ : Modulo.Sends D ⟨q,b,.count⟩ (inspectRow xs) ⟨q,b,.pick⟩
        (reduceRow xs) := Modulo.one D rfl rfl
    exact ⟨ys,hy,(h₁.trans h₂).trans h₃⟩

theorem pop (ha : M.table q b = some a) (x : Bool) (hx : marks Item.bit xs = x.toNat) :
    Modulo.Sends D ⟨q,b,.pop⟩ xs ⟨a.next,x,.pick⟩
      ((Solo.store a xs).map (init (Poly.direction M a.next x))) := by
  apply Modulo.one D rfl
  have hb : decide (x.toNat%4%2 = 1) = x := by cases x <;> rfl
  simp only [Solo.Controller.step,Solo.machine,signal,edit,Solo.insert,dest,next,ha,hx,hb,
    Option.map_some,Option.getD_some,↓reduceIte,constant,Solo.store,map_cons,map_map,Function.comp_def]
  rfl

end UTMs.Binary13.Stack

module

public import UTMs.Binary14.Solo.Invariant

/-!
# From scans to packet operations

The last clock scan leads to promotion instead of thinning the
remaining records. Both operations see the same signal, so a round
has the same cost formula in the two cases.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List Parity

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (q : Q) (b : Bool) (xs : List Item)
    {a : Binary.Action Q}

theorem picking (ha : M.table q b = some a) :
    (machine M).Sends ⟨q,b,.pick⟩ xs ⟨q,b,.check⟩ (choose xs)
      (charge xs.length (marks Item.pick xs)) := by
  apply (machine M).one
  · simp [machine,stop,ha]
  · rfl

theorem checking :
    (machine M).Sends ⟨q,b,.check⟩ xs
      ⟨q,b,if marks Item.clock xs % 4 = 1 then .promote else .count⟩ (tick xs)
      (charge xs.length (marks Item.clock xs)) :=
  (machine M).one rfl rfl

theorem counting :
    (machine M).Sends ⟨q,b,.count⟩ xs ⟨q,b,.pick⟩ (shrink xs)
      (charge xs.length (marks Item.extra xs)) :=
  (machine M).one rfl rfl

theorem promoting :
    (machine M).Sends ⟨q,b,.promote⟩ xs ⟨q,b,.pop⟩
      (xs.map (Item.promote (decide (marks Item.extra xs % 4 = 3))))
      (charge xs.length (marks Item.extra xs)) := by
  apply (machine M).one rfl
  change (Control.mk q b .pop, sweep Item.extra (fun x _ =>
    Item.promote (decide (marks Item.extra xs % 4 = 3)) x) xs) = _
  rw [constant]

def store (a : Binary.Action Q) (xs : List Item) : Memory := fresh a :: xs.map Item.used

theorem popping (ha : M.table q b = some a) (x : Bool) (hx : marks Item.bit xs = x.toNat) :
    (machine M).Sends ⟨q,b,.pop⟩ xs ⟨a.next,x,.pick⟩
      ((store a xs).map (init (Poly.direction M a.next x))) (charge xs.length 0) := by
  have he : charge xs.length (marks Item.bit xs) = charge xs.length 0 := by
    rw [hx]; cases x <;> rfl
  rw [← he]
  apply (machine M).one rfl
  have hb : decide (x.toNat%4%2 = 1) = x := by cases x <;> rfl
  simp only [Controller.step,machine,signal,edit,insert,dest,next,ha,hx,hb,
    Option.map_some,Option.getD_some,↓reduceIte,constant,store,map_cons,map_map,Function.comp_def]
  rfl

def roundCost (n h a e : ℕ) := charge n a + charge n h + charge n e

def cost : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0,n,a,e => roundCost n 1 a e
  | k+1,n,a,e => roundCost n (4^(k+1)) a e + cost k n ((a+3)/4) (e/4)

variable {M q b xs} {w : List Poly.Value} {h k : ℕ}

theorem round (ha : M.table q b = some a) (r : Ready a.move w h (k+1) xs) :
    (machine M).Sends ⟨q,b,.pick⟩ xs ⟨q,b,.pick⟩ (reduceRow xs)
      (roundCost w.length (4^(k+1)) (marks Item.pick xs) (marks Item.extra xs)) := by
  have h₁ := picking M q b xs ha
  have h₂ := checking M q b (choose xs)
  have h₃ := counting M q b (inspectRow xs)
  have hz : 4^(k+1)%4 ≠ 1 := by rw [Nat.pow_succ]; omega
  rw [size_select,choose_clock,r.clock,ite_eq_right hz] at h₂
  rw [size_inspect,extra_count] at h₃
  rw [← r.length]
  exact (h₁.trans h₂).trans h₃

theorem last (ha : M.table q b = some a) (r : Ready a.move w h 0 xs) :
    (machine M).Sends ⟨q,b,.pick⟩ xs ⟨q,b,.pop⟩
      ((inspectRow xs).map (Item.promote (decide (w.length = 4*h))))
      (roundCost w.length 1 (marks Item.pick xs) (marks Item.extra xs)) := by
  have h₁ := picking M q b xs ha
  have h₂ := checking M q b (choose xs)
  have h₃ := promoting M q b (inspectRow xs)
  rw [size_select,choose_clock,r.clock,Nat.pow_zero,ite_eq_left (by decide)] at h₂
  rw [r.promote,size_inspect,extra_count] at h₃
  rw [r.length] at h₁ h₂ h₃
  exact (h₁.trans h₂).trans h₃

end UTMs.Binary14.Solo

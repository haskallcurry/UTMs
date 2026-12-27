module

public import UTMs.Binary14.Poly.Scans

/-!
# Selecting the nearest bit of a stack

Halving the set of candidates never drops the first live record on
the selected side. Once at most one mark remains, its bit can be read
by parity and that record alone can be spent.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List Parity

inductive First (d : Dir) : List Record → Prop
  | nil : First d []
  | skip {x : Record} {xs : List Record} (h : x.data.readAt d = none)
      (hp : x.pick = false) : First d xs → First d (x::xs)
  | hit {x : Record} {xs : List Record} {b : Bool} (h : x.data.readAt d = some b)
      (hp : x.pick = true) : First d (x::xs)

theorem initial_first (d : Dir) (xs : List Value) : First d (xs.map (init d)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [map_cons]
    cases he : x.readAt d with
    | none => exact .skip he (by simp [init,he]) ih
    | some b => exact .hit he (by simp [init,he])

variable {d : Dir} {xs : List Record}

theorem First.choose (h : First d xs) : First d (Poly.choose xs) := by
  induction h with
  | nil => exact .nil
  | @skip x xs he hp _ ih =>
    simp only [Poly.choose,thin,scan,hp,Bool.xor_false,map_cons]
    exact .skip he (by simp [chooseOne,hp,keep]) ih
  | hit he hp =>
    rw [Poly.choose,thin,scan]
    exact .hit he (by simp [chooseOne,hp,keep])

theorem First.shrink (h : First d xs) : First d (shrink xs) := by
  suffices ∀ b, First d ((scan Record.size b xs).2.map fun y => countOne y.1 y.2) from
    this false
  induction h with
  | nil => intro b; exact .nil
  | skip he hp _ ih => intro b; rw [scan]; exact .skip he hp (ih _)
  | hit he hp => intro b; rw [scan]; exact .hit he hp

def content (xs : List Record) := xs.map Record.data
def remaining (xs : List Record) := content (xs.map spend)

theorem zero_pick (hz : marks Record.pick xs = 0) :
    remaining xs = content xs ∧ marks picked xs = 0 := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    rw [marks_cons] at hz
    have hp : x.pick = false := by cases h : x.pick <;> simp [h] at hz ⊢
    obtain ⟨hv,hm⟩ := ih (by omega)
    rw [remaining,content,map_cons,map_cons,← content,← remaining,hv,
      marks_cons,hm]
    simp [spend,hp,picked,content]

theorem stack_cons (d : Dir) (v : Value) (w : List Value) :
    stack d (v::w) = (v.readAt d).toList ++ stack d w := by
  rw [stack,stack,filterMap_cons]
  cases v.readAt d <;> rfl

theorem First.selected (h : First d xs) (hl : marks Record.pick xs ≤ 1) :
    marks picked xs = ((stack d (content xs)).headD false).toNat ∧
    stack d (remaining xs) = (stack d (content xs)).tail ∧
    stack (other d) (remaining xs) = stack (other d) (content xs) := by
  induction h with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | @skip x xs he hp _ ih =>
    rw [marks_cons] at hl
    obtain ⟨h₁,h₂,h₃⟩ := ih (by omega)
    change _ ∧ stack _ ((spend x).data :: remaining xs) = _ ∧
      stack _ ((spend x).data :: remaining xs) = _
    have hs : spend x = x := by rw [spend,hp]; rfl
    have hc : content (x::xs) = x.data :: content xs := rfl
    rw [hc,hs,marks_cons,stack_cons,he,stack_cons,he,
      stack_cons (other d),stack_cons (other d),h₃]
    simp [picked,hp,h₁,h₂]
  | @hit x xs b he hp =>
    rw [marks_cons,hp] at hl
    obtain ⟨hv,hm⟩ := zero_pick (xs := xs) (by simp at hl; omega)
    have ho : x.data.readAt (other d) = none ∧ x.data.value = b := by
      generalize x.data = v at he ⊢
      cases v with
      | spent => cases he
      | bit side val =>
        simp [Value.readAt] at he
        obtain ⟨rfl,rfl⟩ := he
        cases d <;> exact ⟨rfl,rfl⟩
    have hs : remaining (x::xs) = Value.spent :: remaining xs := by
      simp [remaining,content,spend,hp]
    have hc : content (x::xs) = x.data :: content xs := rfl
    rw [hs,hc,marks_cons,hm,hv,stack_cons,he,stack_cons,stack_cons (other d),
      stack_cons (other d),ho.1]
    simp [picked,hp,ho.2,Value.readAt]

theorem First.pop (h : First d xs) (hl : marks Record.pick xs ≤ 1) :
    parityOf picked xs = (stack d (content xs)).headD false ∧
    stack d (remaining xs) = (stack d (content xs)).tail ∧
    stack (other d) (remaining xs) = stack (other d) (content xs) := by
  obtain ⟨h₁,h₂,h₃⟩ := h.selected hl
  refine ⟨?_,h₂,h₃⟩
  rw [parityOf,h₁]
  cases (stack d (content xs)).headD false <;> rfl

end UTMs.Binary14.Poly

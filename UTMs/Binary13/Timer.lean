module

public import UTMs.Binary13.Controller

/-!
# A clock made of data records

One full turn has a power of two many scans. The first true bit
finishes the new record, and the second returns to the data program.
-/

@[expose] public section

namespace UTMs.Binary13.Controller

open List Binary14 Grill13

variable {σ α : Type}

def tick (x : Item α × Bool) := timerEdit x.1 x.2

theorem timer {u v : List Bool} {b : Bool} (h : Scan u v b) (xs : List α) :
    ∃ ys, Parity.scan timerBit false (data xs u) = (b,ys) ∧ ys.map tick = data xs v := by
  induction h with
  | nil =>
    induction xs with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons x xs ih =>
      obtain ⟨ys,he,ht⟩ := ih
      refine ⟨(.inl x,false)::ys,?_,congrArg (Sum.inl x :: ·) ht⟩
      change Parity.scan timerBit false (Sum.inl x :: data xs []) = _
      rw [Parity.scan,timerBit,Bool.xor_false,he]
  | @snoc u v b h c ih =>
    obtain ⟨ys,he,ht⟩ := ih
    have hc : Parity.scan (timerBit (α := α)) b [Sum.inr (b ^^ c)] =
        (c,[(Sum.inr (b ^^ c),b)]) := by cases b <;> cases c <;> rfl
    have hu := Parity.scan_append he hc
    have hv : tick (Sum.inr (b ^^ c),b) = (Sum.inr c : Item α) := by
      cases b <;> cases c <;> rfl
    refine ⟨ys ++ [(Sum.inr (b ^^ c),b)],?_,?_⟩
    · simpa only [data,map_append,map_singleton,append_assoc] using hu
    · rw [map_append,ht,map_singleton,hv]
      simp only [data,map_append,map_singleton,append_assoc]

variable {C : Controller σ α} (D : C.Hardware)

theorem count_clock {u v : List Bool} {b : Bool} (h : Scan u v b)
    (s : σ) (x : α) (bs : List Bool) (xs : List α) :
    Plan.Runs D (.count s x) bs (data xs u) (.emit s x b) bs (data xs v) := by
  obtain ⟨ys,he,ht⟩ := timer h xs
  have ha := Plan.scan D (.count s x) bs (data xs u) rfl
  change Parity.scan (C.plan.signal (.count s x)) false _ = _ at he
  dsimp only at ha
  rw [he] at ha
  rw [← ht]
  exact ha

theorem wait_clock {u v : List Bool} {b : Bool} (h : Scan u v b)
    (s : σ) (xs : List α) :
    Plan.Runs D (.wait s) [] (data xs u) (if b then .run s else .wait s) [] (data xs v) := by
  obtain ⟨ys,he,ht⟩ := timer h xs
  have ha := Plan.scan D (.wait s) [] (data xs u) rfl
  change Parity.scan (C.plan.signal (.wait s)) false _ = _ at he
  dsimp only at ha
  rw [he] at ha
  rw [← ht]
  exact ha

theorem add_one {u v : List Bool} {b : Bool} (h : Scan u v b)
    (s : σ) (x : α) (bs : List Bool) (xs : List α) :
    Plan.Runs D (.count s x) bs (data xs u) (if b then .close s x else .count s x) (b::bs)
      (data xs v) :=
  (count_clock D h s x bs xs).trans (Plan.append_temp D _ _ bs _ b rfl)

theorem last {u v : List Bool} (h : Scan u v true) (s : σ) (x : α) (xs : List α) :
    Plan.Runs D (.count s x) (replicate D.r false) (data xs u) (.wait s) [] (data (x::xs) v) :=
  (add_one D h s x _ xs).trans (Plan.push D (.close s x) (.wait s) _ (.inl x) rfl)

end UTMs.Binary13.Controller

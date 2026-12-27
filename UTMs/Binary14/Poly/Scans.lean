module

public import UTMs.Binary14.Poly.Thin

/-!
# Five controller operations

Separate the records from the clock. Each scan sees signals in at
most one of those two regions.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List Parity Cell

theorem scan_records (f : Cell → Bool) (m : List Record) (t : List Bool)
    (ht : ∀ b, f (timer b) = false) :
    scan f false (row m t) =
      let u := scan (fun r => f (record r)) false m
      (u.1,u.2.map (fun r => (record r.1,r.2)) ++ t.map fun b => (timer b,u.1)) := by
  dsimp only
  generalize he : scan (fun r => f (record r)) false m = z
  rcases z with ⟨p,ys⟩
  have hm := scan_map f record false m
  rw [Function.comp_def,he] at hm
  have hn := scan_map f timer p t
  simp only [Function.comp_def,ht,scan_none,map_map] at hn
  exact scan_append hm hn

theorem scan_clock (m : List Record) (t : List Bool) :
    scan (signal .check) false (row m t) =
      let u := scan id false t
      (u.1,m.map (fun r => (record r,false)) ++ u.2.map fun b => (timer b.1,b.2)) := by
  have hm := scan_map (signal .check) record false m
  simp only [Function.comp_def,signal,scan_none,map_map] at hm
  exact scan_append hm (scan_map (signal .check) timer false t)

def parityOf {α : Type} (f : α → Bool) (xs : List α) := decide (marks f xs % 2 = 1)

theorem parity_eq {α : Type} (f : α → Bool) (xs : List α) :
    (scan f false xs).1 = parityOf f xs := by rw [parity]; simp [parityOf]

variable {Q : Type} (M : Binary.Machine Q) (q : Q) (b : Bool) (m : List Record) (t : List Bool)

theorem to_map {α β : Type} (xs : List α) (f : α → β) :
    (xs.flatMap fun x => [f x]) = xs.map f := by
  induction xs <;> simp_all

theorem check_step :
    (machine M).step ⟨q,b,.check⟩ (row m t) =
      (⟨q,b,if parityOf id t then .pop else .choose⟩,row m (half t)) := by
  rw [Controller.step,show (machine M).signal ⟨q,b,.check⟩ = signal .check from rfl,scan_clock]
  simp only [Controller.update,Controller.issue,machine,next,insert,edit,expand,half,thin,
    parity_eq,flatMap_append,flatMap_map,Function.comp_def,row,map_map]
  simp [to_map]

theorem choose_step :
    (machine M).step ⟨q,b,.choose⟩ (row m t) =
      (⟨q,b,.count⟩,row (choose m) t) := by
  rw [Controller.step,show (machine M).signal ⟨q,b,.choose⟩ = signal .choose from rfl,
    scan_records _ _ _ (fun _ => rfl)]
  simp only [Controller.update,Controller.issue,machine,next,insert,edit,expand,choose,thin,
    signal,flatMap_append,flatMap_map,Function.comp_def,row,map_map]
  simp [to_map]

theorem count_step :
    (machine M).step ⟨q,b,.count⟩ (row m t) =
      (⟨q,b,.check⟩,row (shrink m) t) := by
  rw [Controller.step,show (machine M).signal ⟨q,b,.count⟩ = signal .count from rfl,
    scan_records _ _ _ (fun _ => rfl)]
  simp only [Controller.update,Controller.issue,machine,next,insert,edit,expand,shrink,thin,
    signal,flatMap_append,flatMap_map,Function.comp_def,row,map_map]
  simp [to_map]

def picked (r : Record) := r.pick && r.data.value

theorem pop_step (a : Binary.Action Q) (ha : M.table q b = some a) :
    (machine M).step ⟨q,b,.pop⟩ (row m t) =
      (⟨a.next,parityOf picked m,.push⟩,row (pushed a :: m.map spend) t) := by
  rw [Controller.step,show (machine M).signal ⟨q,b,.pop⟩ = signal .pop from rfl,
    scan_records _ _ _ (fun _ => rfl)]
  simp only [Controller.update,Controller.issue,machine,next,insert,ha,edit,expand,
    show (fun r => signal .pop (record r)) = picked from rfl,
    parity_eq,flatMap_append,flatMap_map,row]
  simp [to_map]
  exact scan_map_left picked false m (record ∘ spend)

def copies (p : Bool) (t : List Bool) := replicate (if p then 2*t.length else t.length) true

theorem double_clock (p : Bool) :
    (t.flatMap fun _ => timer true :: (if p then some (timer true) else none).toList) =
      (copies p t).map timer := by
  induction t with
  | nil => cases p <;> rfl
  | cons a t ih =>
    rw [flatMap_cons,ih]
    cases p <;> simp [copies,Nat.mul_succ,replicate_succ]

theorem push_step :
    (machine M).step ⟨q,b,.push⟩ (row m t) =
      (⟨q,b,.check⟩,row ((m.map Record.data).map (init (direction M q b)))
        (copies (parityOf Record.size m) t)) := by
  rw [Controller.step,show (machine M).signal ⟨q,b,.push⟩ = signal .push from rfl,
    scan_records _ _ _ (fun _ => rfl)]
  simp only [Controller.update,Controller.issue,machine,next,insert,edit,expand,
    signal,parity_eq,flatMap_append,flatMap_map,Function.comp_def,row,map_map]
  rw [double_clock]
  simp [to_map]
  exact scan_map_left Record.size false m (record ∘ init (direction M q b) ∘ Record.data)

end UTMs.Binary14.Poly

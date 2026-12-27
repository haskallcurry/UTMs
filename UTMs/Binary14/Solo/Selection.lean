module

public import UTMs.Binary14.Solo.Machine

/-!
# One round of record selection

The clock is a power of four. Before it reaches one, each group of
four active clock records becomes one. The other records count down
with rounding towards zero. The first marked candidate always survives.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List Parity

def choose := sweep Item.pick Item.choose
def tick := sweep Item.clock Item.tick
def shrink := sweep Item.extra Item.count
def inspectRow (xs : List Item) := tick (choose xs)
def reduceRow (xs : List Item) := shrink (inspectRow xs)
def view (xs : List Item) := xs.map Item.project

theorem size_select (xs : List Item) : (choose xs).length = xs.length := scan_size _ _ _ _
theorem size_inspect (xs : List Item) : (inspectRow xs).length = xs.length :=
  (scan_size _ _ _ _).trans (size_select xs)
theorem size_reduce (xs : List Item) : (reduceRow xs).length = xs.length :=
  (scan_size _ _ _ _).trans (size_inspect xs)

theorem tick_other (x : Item) (q : ℕ) :
    (x.tick q).project = x.project ∧ (x.tick q).extra = x.extra ∧ (x.tick q).base = x.base := by
  rcases x with ⟨_,_,_|_,_⟩ <;> exact ⟨rfl,rfl,rfl⟩

theorem shrink_other (x : Item) (q : ℕ) :
    (x.count q).project = x.project ∧ (x.count q).clock = x.clock ∧
    (x.count q).base = x.base := by
  rcases x with ⟨_,_,_|_,_⟩ <;> exact ⟨rfl,rfl,rfl⟩

theorem choose_clock (xs : List Item) : marks Item.clock (choose xs) = marks Item.clock xs :=
  congrArg (count true) (preserve Item.pick Item.choose Item.clock Item.clock (fun _ _ => rfl) xs)

theorem clock_count (xs : List Item) :
    marks Item.clock (inspectRow xs) = (marks Item.clock xs+3)/4 := by
  rw [← choose_clock xs]
  refine quarter Item.clock Item.tick true ?_ (choose xs)
  rintro ⟨_,_,_|_,_⟩ q <;> rfl

theorem extra_count (xs : List Item) :
    marks Item.extra (inspectRow xs) = marks Item.extra xs := by
  rw [marks,inspectRow,tick,preserve _ _ _ _ (fun x q => (tick_other x q).2.1),
    choose,preserve _ Item.choose Item.extra Item.extra (fun _ _ => rfl)]
  rfl

theorem size_count (xs : List Item) :
    marks Item.extra (reduceRow xs) = marks Item.extra xs / 4 := by
  rw [← extra_count xs]
  refine quarter Item.extra Item.count false ?_ (inspectRow xs)
  rintro ⟨_,_,_|_,_⟩ q <;> rfl

theorem reduce_clock (xs : List Item) :
    marks Item.clock (reduceRow xs) = (marks Item.clock xs+3)/4 := by
  rw [← clock_count,marks,reduceRow,shrink,preserve _ _ _ _ (fun x q => (shrink_other x q).2.1)]
  rfl

theorem inspect_base (xs : List Item) : marks Item.base (inspectRow xs) = marks Item.base xs := by
  rw [marks,inspectRow,tick,preserve _ _ _ _ (fun x q => (tick_other x q).2.2),
    choose,preserve _ Item.choose Item.base Item.base (fun _ _ => rfl)]
  rfl

theorem reduce_base (xs : List Item) : marks Item.base (reduceRow xs) = marks Item.base xs := by
  rw [← inspect_base xs,marks,reduceRow,shrink,preserve _ _ _ _ (fun x q => (shrink_other x q).2.2)]
  rfl

theorem inspect_view (xs : List Item) : view (inspectRow xs) = view (choose xs) :=
  preserve _ _ _ _ (fun x q => (tick_other x q).1) (choose xs)

theorem reduce_view (xs : List Item) : view (reduceRow xs) = view (inspectRow xs) :=
  preserve _ _ _ _ (fun x q => (shrink_other x q).1) (inspectRow xs)

theorem same_data (xs : List Item) : Poly.content (view (inspectRow xs)) = Poly.content (view xs) := by
  rw [inspect_view,Poly.content,view,map_map]
  rw [Poly.content,view,map_map]
  exact preserve Item.pick Item.choose (Poly.Record.data ∘ Item.project)
    (Poly.Record.data ∘ Item.project) (fun _ _ => rfl) xs

theorem pick_count (xs : List Item) :
    marks Item.pick (inspectRow xs) = (marks Item.pick xs+3)/4 := by
  have hp (x : Item) (q : ℕ) : (x.tick q).pick = x.pick := by
    exact congrArg Poly.Record.pick (tick_other x q).1
  rw [marks,inspectRow,tick,preserve _ _ _ _ hp]
  exact quarter Item.pick Item.choose true (fun _ _ => rfl) xs

theorem reduce_pick (xs : List Item) :
    marks Item.pick (reduceRow xs) = (marks Item.pick xs+3)/4 := by
  have hp (x : Item) (q : ℕ) : (x.count q).pick = x.pick :=
    congrArg Poly.Record.pick (shrink_other x q).1
  rw [← pick_count,marks,reduceRow,shrink,preserve _ _ _ _ hp]
  rfl

theorem first_kept {d : Dir} (xs : List Item) (h : Poly.First d (view xs)) :
    Poly.First d (view (inspectRow xs)) := by
  rw [inspect_view]
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    change Poly.First d (x.project :: view xs) at h
    cases h with
    | skip he hp ht =>
      change x.pick = false at hp
      simp only [view,choose,sweep,scanFrom,hp,Bool.toNat_false,Nat.zero_add,Nat.zero_mod,map_cons]
      exact .skip he (by simp [Item.project,Item.choose,keep,hp]) (ih ht)
    | hit he hp =>
      change x.pick = true at hp
      rw [choose,sweep,scanFrom]
      exact .hit he (by simp [Item.project,Item.choose,keep,hp])

end UTMs.Binary14.Solo

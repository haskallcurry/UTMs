module

public import UTMs.Binary14.Motion.Stats

/-!
# Shared representations of long queues

A level is a dictionary of words indexed by the symbols in the next
level. The last level is a literal list. Expansion is just the
mathematical specification and can be exponentially larger than the
dictionaries. An invalid dictionary index always denotes the empty word.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

inductive Phrase : Type → Type 1 where
  | direct {α : Type} (xs : List α) : Phrase α
  | sub {α : Type} (d : List (List α)) (p : Phrase ℕ) : Phrase α

namespace Phrase

open List

variable {α β : Type}

def look (d : List (List α)) (i : ℕ) : List α := d[i]?.getD []

def expand : {α : Type} → Phrase α → List α
  | _, direct xs => xs
  | _, sub d p => p.expand.flatMap (look d)

def symbols : Phrase α → List α
  | direct xs => xs
  | sub d _ => d.flatten

theorem mem_symbols {x : α} {p : Phrase α} (h : x ∈ p.expand) : x ∈ p.symbols := by
  cases p with
  | direct _ => exact h
  | sub d p =>
    rw [expand,mem_flatMap] at h
    obtain ⟨i,_,hi⟩ := h
    rw [look] at hi
    cases he : d[i]? with
    | none => simp [he] at hi
    | some w =>
      rw [he,Option.getD_some] at hi
      exact mem_flatten.mpr ⟨w,mem_of_getElem? he,hi⟩

def map (p : Phrase α) (f : α → β) : Phrase β :=
  match p with
  | direct xs => direct (xs.map f)
  | sub d p => sub (d.map (List.map f)) p

theorem look_map (d : List (List α)) (f : α → β) (i : ℕ) :
    look (d.map (List.map f)) i = (look d i).map f := by
  simp only [look,getElem?_map]
  cases d[i]? <;> rfl

theorem map_ok (p : Phrase α) (f : α → β) : (p.map f).expand = p.expand.map f := by
  cases p with
  | direct _ => rfl
  | sub d p =>
    rw [map,expand,expand,map_flatMap]
    exact flatMap_congr (fun i _ => look_map d f i)

/-- Introduce a new level consisting of the images of the used symbols. -/
def lower [DecidableEq α] (p : Phrase α) (f : α → List β) : Phrase β :=
  let keys := p.symbols.eraseDups
  sub (keys.map f) (p.map (fun x => keys.idxOf x))

theorem lower_ok [DecidableEq α] (p : Phrase α) (f : α → List β) :
    (p.lower f).expand = p.expand.flatMap f := by
  rw [lower,expand,map_ok,flatMap_map]
  apply flatMap_congr
  intro x hx
  rw [look,getElem?_map,getElem?_idxOf (mem_eraseDups.mpr (mem_symbols hx))]
  rfl

def rename [DecidableEq α] (d u : List (List α)) (i : ℕ) :=
  match d[i]? with
  | some xs => u.idxOf xs
  | none => u.length

theorem rename_ok [DecidableEq α] (d : List (List α)) (i : ℕ) :
    look d.eraseDups (rename d d.eraseDups i) = look d i := by
  simp only [look,rename]
  cases he : d[i]? with
  | none => rw [getElem?_eq_none le_rfl]
  | some w => rw [getElem?_idxOf (mem_eraseDups.mpr (mem_of_getElem? he))]

/-- Merge equal words, working from the alphabet back to the root. -/
def merge : {α β : Type} → [DecidableEq β] → Phrase α → (α → β) → Phrase β
  | _, _, _, direct xs, f => direct (xs.map f)
  | _, _, _, sub d p, f =>
    let next := d.map (List.map f)
    let u := next.eraseDups
    sub u (p.merge (rename next u))

theorem merge_ok [DecidableEq β] (p : Phrase α) (f : α → β) :
    (p.merge f).expand = p.expand.map f := by
  induction p generalizing β with
  | direct _ => rfl
  | sub d p ih =>
    rw [merge,expand,expand,ih,flatMap_map,map_flatMap]
    apply flatMap_congr
    intro i _
    rw [rename_ok,look_map]

/-- When a new pair of children appears, keep the first four tags
together. This puts the next pass back on entry boundaries. -/
def split [DecidableEq α] : Phrase α → Phrase α
  | direct xs =>
    if xs.length > 7 then sub [xs.take 4, xs.drop 4] (direct [0,1]) else direct xs
  | sub d p =>
    if d.any (fun xs => xs.length > 7) then
      (p.lower fun i => [(look d i).take 4,(look d i).drop 4]).lower id
    else sub d p

theorem split_ok [DecidableEq α] (p : Phrase α) : p.split.expand = p.expand := by
  cases p with
  | direct xs =>
    rw [split]
    split
    · change xs.take 4 ++ (xs.drop 4 ++ []) = xs
      rw [append_nil,take_append_drop]
    · rfl
  | sub d p =>
    rw [split]
    split
    · rw [lower_ok,lower_ok,flatMap_assoc,expand]
      apply flatMap_congr
      intro i _
      simp only [flatMap_cons,id_eq,flatMap_nil,append_nil,take_append_drop]
    · rfl

def clean [DecidableEq α] (p : Phrase α) := p.split.merge id

theorem clean_ok [DecidableEq α] (p : Phrase α) : p.clean.expand = p.expand := by
  rw [clean,merge_ok,split_ok,List.map_id]

end Phrase

end UTMs.Binary14.Motion

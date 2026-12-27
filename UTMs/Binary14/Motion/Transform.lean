module

public import UTMs.Binary14.Motion.Phrase
public import UTMs.Binary14.Compact.Pass

/-!
# One whole pass on a shared queue

At each level tabulate the action of each dictionary word starting in
each possible state. The next level emits pairs of an incoming state
and a dictionary index. On the way back from the root, retain just
the pairs used, then expand the bottom level to the emitted tags.
-/

@[expose] public section

namespace UTMs.Binary14.Motion.Phrase

open List

variable {α β σ : Type}

def scan (f : σ → α → σ × List β) : σ → List α → σ × List β
  | s, [] => (s, [])
  | s, x :: xs =>
    let a := f s x
    let r := scan f a.1 xs
    (r.1,a.2 ++ r.2)

theorem scan_append (f : σ → α → σ × List β) (s : σ) (xs ys : List α) :
    scan f s (xs ++ ys) =
      let a := scan f s xs
      let b := scan f a.1 ys
      (b.1, a.2 ++ b.2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [cons_append,scan,ih,append_assoc]

def route (g : σ → ℕ → σ × List β) (s : σ) (i : ℕ) := ((g s i).1,[(s,i)])

def restore (g : σ → ℕ → σ × List β) (p : σ × ℕ) := (g p.1 p.2).2

theorem scan_sub (f : σ → α → σ × List β) (d : List (List α)) (s : σ) (xs : List ℕ)
    (g : σ → ℕ → σ × List β) (hg : ∀ s i, g s i = scan f s (look d i)) :
    scan f s (xs.flatMap (look d)) =
      let r := scan (route g) s xs
      (r.1, r.2.flatMap (restore g)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [flatMap_cons,scan_append]
    simp only [ih,scan,route,restore,hg,singleton_append,flatMap_cons]

variable [DecidableEq σ]

/-- Precompute one table per level. The fallback handles any missing
state or index, so correctness does not depend on bounds checks. -/
def table (ss : List σ) (f : σ → α → σ × List β) (d : List (List α)) :=
  d.map fun w => ss.map fun s => scan f s w

def useTable (ss : List σ) (f : σ → α → σ × List β) (d : List (List α))
    (t : List (List (σ × List β))) (s : σ) (i : ℕ) :=
  match (look t i)[ss.idxOf s]? with
  | some z => z
  | none => scan f s (look d i)

theorem useTable_ok (ss : List σ) (f : σ → α → σ × List β) (d : List (List α))
    (s : σ) (i : ℕ) : useTable ss f d (table ss f d) s i = scan f s (look d i) := by
  simp only [useTable,table,look,getElem?_map]
  cases d[i]? with
  | none => rfl
  | some xs =>
    simp only [Option.map_some,Option.getD_some]
    by_cases h : s ∈ ss
    · rw [getElem?_map,getElem?_idxOf h]
      rfl
    · rw [getElem?_map,idxOf_eq_length_iff.mpr h,getElem?_eq_none le_rfl]
      rfl

def transform (ss : List σ) :
    {α β : Type} → (σ → α → σ × List β) → σ → Phrase α → σ × Phrase β
  | _, _, f, s, direct xs =>
    let z := scan f s xs
    (z.1,direct z.2)
  | _, _, f, s, sub d p =>
    let g := useTable ss f d (table ss f d)
    let z := transform ss (route g) s p
    (z.1,z.2.lower (restore g))

theorem transform_ok (ss : List σ) (f : σ → α → σ × List β) (s : σ) (p : Phrase α) :
    scan f s p.expand =
      let r := transform ss f s p
      (r.1,r.2.expand) := by
  induction p generalizing β with
  | direct _ => rfl
  | sub d p ih =>
    rw [expand,scan_sub f d s _ _ (useTable_ok ss f d),ih,transform]
    simp only [lower_ok]

def action (T : Compact.Rules α) (q : ℕ) (x : α) := (Compact.advance q (T.move x),T.out x q)

theorem scan_pass (T : Compact.Rules α) (q : ℕ) (xs : List α) :
    Compact.pass T q xs = scan (action T) q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => rw [Compact.pass,scan,ih]; rfl

def turn [DecidableEq α] (T : Compact.Rules α) (q : ℕ) (p : Phrase α) :=
  let z := transform [0,1,2,3] (action T) q p
  (z.1,z.2.clean)

theorem turn_ok [DecidableEq α] (T : Compact.Rules α) (q : ℕ) (p : Phrase α) :
    Compact.pass T q p.expand = ((turn T q p).1,(turn T q p).2.expand) := by
  rw [scan_pass,transform_ok [0,1,2,3]]
  simp only [turn,clean_ok]

end UTMs.Binary14.Motion.Phrase

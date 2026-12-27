module

public import UTMs.Binary14.Motion.Phrase
public import UTMs.Binary14.Compact.Image

/-!
# Loading two large stacks

Each level halves the run lengths, with a possible last singleton.
This evaluates the initial row without constructing either unary stack.
-/

@[expose] public section

namespace UTMs.Binary14.Motion.Phrase

open List

variable {α β : Type}

def emit (r : α × ℕ) := replicate r.2 r.1

def single (x : α) (n : ℕ) := if n = 0 then [] else [(x,n)]

theorem single_ok (x : α) (n : ℕ) : (single x n).flatMap emit = replicate n x := by
  by_cases hn : n = 0
  · rw [hn]; rfl
  · rw [single,ite_eq_right hn,flatMap_singleton]; rfl

theorem emit_ok (f : α → List β) (x : α) (m n : ℕ) (y : β) (h : f x = replicate m y) :
    (replicate n x).flatMap f = replicate (m*n) y := by
  induction n with
  | zero => rw [Nat.mul_zero]; rfl
  | succ n ih =>
    rw [replicate_succ,flatMap_cons,h,ih,replicate_append_replicate,Nat.mul_succ,Nat.add_comm]

variable [DecidableEq α]

def dict (rs : List (α × ℕ)) := rs.flatMap fun r => [[r.1,r.1],[r.1]]

def halve (d : List (List α)) (r : α × ℕ) :=
  single (d.idxOf [r.1,r.1]) (r.2/2) ++ single (d.idxOf [r.1]) (r.2%2)

theorem halve_ok {rs : List (α × ℕ)} {r : α × ℕ} (h : r ∈ rs) :
    ((halve (dict rs) r).flatMap emit).flatMap (look (dict rs)) = emit r := by
  have ha : [r.1,r.1] ∈ dict rs := mem_flatMap.mpr ⟨r,h,mem_cons_self⟩
  have hb : [r.1] ∈ dict rs := mem_flatMap.mpr ⟨r,h,by simp⟩
  have h₁ : look (dict rs) ((dict rs).idxOf [r.1,r.1]) = replicate 2 r.1 := by
    rw [look,getElem?_idxOf ha]; rfl
  have h₂ : look (dict rs) ((dict rs).idxOf [r.1]) = replicate 1 r.1 := by
    rw [look,getElem?_idxOf hb]; rfl
  rw [halve,flatMap_append,single_ok,single_ok,flatMap_append,
    emit_ok _ _ _ _ _ h₁,emit_ok _ _ _ _ _ h₂,replicate_append_replicate,Nat.one_mul,
    Nat.div_add_mod]
  rfl

def fromRuns : {α : Type} → [DecidableEq α] → ℕ → List (α × ℕ) → Phrase α
  | _, _, 0, rs => direct (rs.flatMap emit)
  | _, _, k+1, rs =>
    let d := dict rs
    sub d (fromRuns k (rs.flatMap (halve d)))

theorem fromRuns_ok (k : ℕ) (rs : List (α × ℕ)) :
    (fromRuns k rs).expand = rs.flatMap emit := by
  induction k generalizing α with
  | zero => rfl
  | succ k ih =>
    rw [fromRuns,expand,ih,flatMap_assoc,flatMap_assoc]
    apply flatMap_congr
    intro x h
    simpa only [flatMap_assoc] using halve_ok h

variable {Q : Type} [DecidableEq Q]

open Compact (middleSize letters first)
open Result (entry initial)

def stackRuns (c : Binary.Config Q) :=
  let f := Binary.Letter.broadcast c.state
  [(f .header,1),(f .L,Binary.number c.tape.left),(f .R,Binary.number c.tape.right),
    (f .trailer,1),(.dummy,letters c - middleSize c)]

def start (c : Binary.Config Q) :=
  (fromRuns (Nat.clog 2 (middleSize c)) (stackRuns c)).lower (fun x => first (entry x))

theorem start_ok (c : Binary.Config Q) : (start c).expand = Compact.row (initial c) := by
  rw [start,lower_ok,fromRuns_ok,Compact.row,initial,flatMap_map]
  simp only [stackRuns,flatMap_cons,flatMap_nil,emit,replicate_one,append_nil,letters,
    Compact.middleSize_ok,Binary.middle,Binary.cells,append_assoc]

end UTMs.Binary14.Motion.Phrase

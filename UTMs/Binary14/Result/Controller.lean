module

public import UTMs.Binary14.Result.Balance
public import UTMs.Binary14.BlockPass

/-!
# A packet table with an observable result

The second child absorbs any extra output from a phase change. The first
child remembers one bit from the parent for the final count. At a stop
the counter moves off phase and the remaining packets turn into finite
delays. These delays are part of the output encoding.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open List Counter
open Expansion (phase cursor index digit displacement)

structure Entry (α : Type) where
  letter : α
  long : Bool
  marked : Bool
  deriving DecidableEq, Repr

inductive Item (α : Type)
  | small (e : Entry α) (second : Bool) (index : Fin 19)
  | large (letter : α) (stage index : Fin 36)
  | delay (ticks : Fin 19)
  deriving DecidableEq, Repr

variable {α : Type}

def smallIndex (i : ℕ) : Fin 19 := ⟨i%19, Nat.mod_lt _ (by decide)⟩

def small (e : Entry α) (s : Bool) (j : ℕ) := Item.small e s (smallIndex j)

def large (x : α) (n j : ℕ) := Item.large x (digit n) (digit j)

def block (s : Bool) (e : Entry α) :=
  (range (size (mode s e.long))).map (small e s)

def group (n : ℕ) (x : α) := (range n).map (large x n)

def row (es : List (Entry α)) := es.flatMap (block false)

@[simp] theorem length_block (s : Bool) (e : Entry α) :
    (block s e).length = size (mode s e.long) := by simp [block]

@[simp] theorem length_group (n : ℕ) (x : α) : (group n x).length = n := by simp [group]

def after_small (e : Entry α) (s : Bool) (j : ℕ) :=
  if s then large e.letter 19 j else small e true j

def fee (q : ℕ) : Fin 19 := if q = 0 then 18 else 10

def final_delay (e : Entry α) (j t : ℕ) : Fin 19 :=
  if e.marked ∧ j = 0 ∧ t = 0 then 2 else 0

def shortWrite (e : Entry α) (s : Bool) (j q t : ℕ) : Item α :=
  let a := mode s e.long
  if q = incoming false a j then after_small e s (place false a j + t)
  else if q = incoming true a j then after_small e s (place true a j + t)
  else .delay (final_delay e j t)

variable (G : Genera.Grammar α) (mark : α → Bool)

def leftChild (p : Bool) (x : α) : Entry α := ⟨(G.children p x).1, false, mark x⟩

def rightChild (p : Bool) (x : α) : Entry α := ⟨(G.children p x).2, p && G.width x, false⟩

def spawn : Bool → List α → List (Entry α)
  | _, [] => []
  | p, x :: xs =>
    leftChild G mark p x :: rightChild G p x :: spawn (p ^^ G.width x) xs

def slot (p : Bool) (x : α) (n k : ℕ) : Item α :=
  if n < 35 then large x (n+1) k
  else if k < 18 then small (leftChild G mark p x) false k
  else small (rightChild G p x) false (k-18)

def alphabet : List (Item α) :=
  (finRange 19).map Item.delay ++ G.letters.flatMap fun x =>
    ((finRange 36).flatMap fun n => (finRange 36).map (Item.large x n)) ++
    [false, true].flatMap fun f => [false, true].flatMap fun b =>
      [false, true].flatMap fun s => (finRange 19).map (Item.small ⟨x, f, b⟩ s)

theorem covered (a : Item α) : a ∈ alphabet G := by
  have hb (b : Bool) : b ∈ [false, true] := by cases b <;> decide
  rw [alphabet, mem_append]
  cases a with
  | delay d => exact .inl (mem_map.mpr ⟨d, mem_finRange _, rfl⟩)
  | large x n i => exact .inr (mem_flatMap.mpr ⟨x, G.covers x, mem_append.mpr (.inl
      (mem_flatMap.mpr ⟨n, mem_finRange _, mem_map.mpr ⟨i, mem_finRange _, rfl⟩⟩))⟩)
  | small e s i =>
    obtain ⟨x, f, b⟩ := e
    refine .inr (mem_flatMap.mpr ⟨x, G.covers x, mem_append.mpr (.inr ?_)⟩)
    exact mem_flatMap.mpr ⟨f, hb _, mem_flatMap.mpr ⟨b, hb _,
      mem_flatMap.mpr ⟨s, hb _, mem_map.mpr ⟨i, mem_finRange _, rfl⟩⟩⟩⟩

variable [DecidableEq α]

def move : Item α → Shift
  | .delay d => if d.val = 0 then .down else .same
  | .small e s j =>
    if s = false ∧ e.letter = G.stop ∧ j.val = 0 then .same
    else change (mode s e.long) j
  | .large x n j => displacement (G.width x) n j

def write : Item α → ℕ → ℕ → Item α
  | .delay d, _, _ => .delay ⟨d.val-1, by omega⟩
  | .small e s j, q, t =>
    if s = false ∧ e.letter = G.stop ∧ j.val = 0 then .delay (if t = 0 then fee q else 0)
    else shortWrite e s j q t
  | .large x n j, q, t =>
    if q = cursor false (G.width x) n j then slot G mark false x n (index false (G.width x) n j + t)
    else slot G mark true x n (index true (G.width x) n j + t)

def table : Table (Item α) := ⟨alphabet G, covered G, move G, write G mark⟩

end UTMs.Binary14.Result

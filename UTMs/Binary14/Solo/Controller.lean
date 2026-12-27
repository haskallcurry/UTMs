module

public import UTMs.Binary14.Parity.Controller

/-!
# A four-pass scan with a single packet per record

Each record sees the number of earlier signals and the number of
signals in the whole row, both modulo four. A scan can add a new
record at the front. Four header packets supply the space to do this.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List Parity

structure Controller (σ α : Type) where
  states : List σ
  covers : ∀ s, s ∈ states
  values : List α
  contains : ∀ x, x ∈ values
  stop : σ → Option Bool
  signal : σ → α → Bool
  next : σ → ℕ → σ
  push : σ → ℕ → Option α
  edit : σ → α → ℕ → ℕ → α

inductive Header
  | start | wait | trim (total : Fin 4) | reset (total : Fin 4)
  deriving DecidableEq, Repr

inductive Phase
  | start | wait (before : Fin 4) (undo : Bool) | trim (undo : Bool) | reset
  deriving DecidableEq, Repr

inductive Slot (σ α : Type)
  | drain | pad | drop
  | header (s : σ) (i : Fin 4) (pass : Header)
  | body (s : σ) (x : α) (pass : Phase)
  deriving DecidableEq, Repr

variable {σ α β : Type}

instance : Inhabited (Slot σ α) := ⟨.drain⟩

def scanFrom (f : α → Bool) (g : α → ℕ → β) : ℕ → List α → List β
  | _, [] => []
  | q, x::xs => g x q :: scanFrom f g ((q + (f x).toNat)%4) xs

def sweep (f : α → Bool) (g : α → ℕ → β) := scanFrom f g 0

def residue (q : ℕ) : Fin 4 := ⟨q%4,Nat.mod_lt _ (by decide)⟩

namespace Controller

open Slot

variable (P : Controller σ α)

def step (s : σ) (xs : List α) :=
  let p := marks (P.signal s) xs % 4
  (P.next s p,(P.push s p).toList ++ sweep (P.signal s) (fun x b => P.edit s x b p) xs)

def heads (s : σ) (k : Header) : List (Slot σ α) :=
  [header s 0 k, header s 1 k, header s 2 k, header s 3 k]

def records (s : σ) (k : Phase) (xs : List α) := xs.map fun x => body s x k

def start (s : σ) (xs : List α) : Counter.Cfg (Slot σ α) :=
  ⟨0,heads s .start ++ records s .start xs⟩

theorem start_size (s : σ) (xs : List α) : (start s xs).data.length = 4+xs.length := by
  simp [start,heads,records]; omega

def headers : List Header :=
  .start :: .wait :: ((finRange 4).map Header.trim ++ (finRange 4).map Header.reset)

def phases : List Phase :=
  .start :: .reset :: [false,true].flatMap fun b =>
    .trim b :: (finRange 4).map fun i => .wait i b

theorem all_headers (k : Header) : k ∈ headers := by cases k <;> simp [headers]

theorem all_phases (k : Phase) : k ∈ phases := by
  cases k with
  | start | reset => decide
  | trim b => cases b <;> decide
  | wait i b => cases b <;> simp [phases]

def names : List (Slot σ α) :=
  drain :: pad :: drop :: P.states.flatMap fun s =>
    ((finRange 4).flatMap fun i => headers.map (header s i)) ++
      P.values.flatMap fun x => phases.map (body s x)

theorem complete (z : Slot σ α) : z ∈ P.names := by
  cases z with
  | drain | pad | drop => simp [names]
  | header s i k =>
    refine mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ ?_))
    exact mem_flatMap.mpr ⟨s,P.covers _,mem_append.mpr (.inl
      (mem_flatMap.mpr ⟨i,mem_finRange _,mem_map_of_mem (all_headers k)⟩))⟩
  | body s x k =>
    refine mem_cons_of_mem _ (mem_cons_of_mem _ (mem_cons_of_mem _ ?_))
    exact mem_flatMap.mpr ⟨s,P.covers _,mem_append.mpr (.inr
      (mem_flatMap.mpr ⟨x,P.contains _,mem_map_of_mem (all_phases k)⟩))⟩

variable [DecidableEq σ] [DecidableEq α]

def address : Slot σ α → ℕ
  | .drain => 0
  | .pad => 1
  | .drop => 2
  | .header s i k => 3 + (40+12*P.values.length)*P.states.idxOf s + 10*i.val + headers.idxOf k
  | .body s x k => 43 + (40+12*P.values.length)*P.states.idxOf s + 12*P.values.idxOf x +
      phases.idxOf k

/-- Check the calculated address against the finite list. -/
def index (z : Slot σ α) :=
  let i := P.address z
  if P.names.toArray[i]? = some z then i else P.names.idxOf z

theorem recover (z : Slot σ α) : P.names.toArray[P.index z]? = some z := by
  unfold index
  dsimp only
  split
  · assumption
  · simpa using getElem?_idxOf (P.complete z)

theorem bound (z : Slot σ α) : P.index z < P.names.length := by
  by_contra! h
  have he := P.recover z
  rw [Array.getElem?_eq_none (by simpa using h)] at he
  cases he

end Controller

end UTMs.Binary14.Solo

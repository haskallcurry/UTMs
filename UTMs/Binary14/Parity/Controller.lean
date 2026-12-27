module

public import UTMs.Binary14.Parity.Finish

/-!
# A finite controller for rows of records

The header stores the parity left by the preceding scan. Its signal
cancels that bit before reading the records. The next header may insert
one record. Each record can update itself or split in two.
-/

@[expose] public section

namespace UTMs.Binary14.Parity

open List

variable {σ α β : Type}

inductive Letter (σ α : Type)
  | head (s : σ) (prior : Bool)
  | body (s : σ) (x : α)
  deriving DecidableEq, Repr

structure Controller (σ α : Type) where
  states : List σ
  covers : ∀ s, s ∈ states
  values : List α
  contains : ∀ x, x ∈ values
  stop : σ → Option Bool
  signal : σ → α → Bool
  next : σ → Bool → σ
  push : σ → Bool → Option α
  edit : σ → α → Bool → Bool → α × Option α

def marks (f : α → Bool) (xs : List α) := (xs.map f).count true

theorem marks_cons (f : α → Bool) (x : α) (xs : List α) :
    marks f (x::xs) = (f x).toNat + marks f xs := by
  simp [marks,count_cons]
  cases f x <;> simp [Nat.add_comm]

/-- Exclusive prefix parity, together with the parity after the row. -/
def scan (f : α → Bool) : Bool → List α → Bool × List (α × Bool)
  | b, [] => (b,[])
  | b, x::xs =>
    let r := scan f (b ^^ f x) xs
    (r.1,(x,b)::r.2)

theorem scan_append {f : α → Bool} {b p q : Bool} {xs ys : List α} {us vs : List (α × Bool)}
    (hx : scan f b xs = (p,us)) (hy : scan f p ys = (q,vs)) :
    scan f b (xs ++ ys) = (q,us ++ vs) := by
  induction xs generalizing b us with
  | nil => cases hx; exact hy
  | cons x xs ih =>
    rw [scan] at hx
    cases he : scan f (b ^^ f x) xs with
    | mk r zs =>
      rw [he] at hx
      cases hx
      rw [cons_append,scan,ih he]
      rfl

theorem scan_map (f : β → Bool) (g : α → β) (b : Bool) (xs : List α) :
    scan f b (xs.map g) =
      let u := scan (f ∘ g) b xs
      (u.1,u.2.map fun y => (g y.1,y.2)) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [map_cons,scan,ih,scan]
    rfl

def expand (x : α × Option α) := x.1 :: x.2.toList

def output (f : α → β) (x : α × Option α) : Output β :=
  match x.2 with
  | none => .one (f x.1)
  | some y => .two (f x.1) (f y)

theorem output_active (f : α → β) (x : α × Option α) : (output f x).active := by
  rcases x with ⟨x,_ | y⟩ <;> trivial

theorem output_letters (f : α → β) (x : α × Option α) :
    (output f x).letters = (expand x).map f := by
  rcases x with ⟨x,_ | y⟩ <;> rfl

namespace Controller

open Letter

variable (P : Controller σ α)

def row (b : Bool) (s : σ) (xs : List α) := Letter.head s b :: xs.map (body s)

def issue (s : σ) (p : Bool) (x : α × Bool) := expand (P.edit s x.1 x.2 p)

def update (s : σ) (p : Bool) (ys : List (α × Bool)) :=
  (P.push s p).toList ++ ys.flatMap (P.issue s p)

def step (s : σ) (xs : List α) :=
  let v := scan (P.signal s) false xs
  (P.next s v.1,P.update s v.1 v.2)

def emit : Letter σ α → Bool → Bool → Output (Letter σ α)
  | .head s _, _, p =>
    match P.stop s with
    | some b => .finish b
    | none =>
      let u : Letter σ α := .head (P.next s p) p
      match P.push s p with
      | none => .one u
      | some x => .two u (.body (P.next s p) x)
  | .body s x, b, p =>
    match P.stop s with
    | some _ => .finish false
    | none => output (body (P.next s p)) (P.edit s x b p)

def gate : Gate (Letter σ α) where
  letters := P.states.flatMap fun s => Letter.head s false :: Letter.head s true :: P.values.map (body s)
  covers := by
    rintro (⟨s,b⟩ | ⟨s,x⟩)
    · apply mem_flatMap.mpr
      exact ⟨s,P.covers _,by cases b <;> simp⟩
    · exact mem_flatMap.mpr ⟨s,P.covers _,mem_cons_of_mem _ (mem_cons_of_mem _
        (mem_map_of_mem (P.contains _)))⟩
  signal := fun
    | .head _ b => b
    | .body s x => P.signal s x
  emit := P.emit

def start (b : Bool) (s : σ) (xs : List α) := Gate.initial b (row b s xs)

theorem row_length (b : Bool) (s : σ) (xs : List α) : (row b s xs).length = xs.length+1 := by
  simp [row]

theorem scan_body (s : σ) (b : Bool) (xs : List α) :
    P.gate.scanFrom b (xs.map (body s)) =
      let v := scan (P.signal s) b xs
      (v.1,v.2.map fun y => (body s y.1,y.2)) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [map_cons,Gate.scanFrom,ih,scan]
    rfl

theorem process (s : σ) (b : Bool) (xs : List α) :
    P.gate.process b (row b s xs) =
      let v := scan (P.signal s) false xs
      (v.1, P.emit (.head s b) b v.1 :: v.2.map (fun x => P.emit (.body s x.1) x.2 v.1)) := by
  rw [row,Gate.process,Gate.scanFrom,P.scan_body]
  have hb : (b ^^ P.gate.signal (.head s b)) = false := by cases b <;> rfl
  rw [hb]
  simp only [Gate.results,map_cons,map_map]
  rfl

end Controller

end UTMs.Binary14.Parity

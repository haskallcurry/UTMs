module

public import UTMs.Binary14.Solo.Quarter
public import UTMs.Binary14.Solo.Finish
public import UTMs.Binary14.Poly.Step

/-!
# A clock inside the stack records

The memory has n positive records, of which h form the clock.
Here h is a power of four and h ≤ n ≤ 4h. On each round we thin
three disjoint or overlapping selections of records. The clock
and the other n-h records share the active bit because their sets
are disjoint. The third selection is the set of possible stack tops.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List
open Poly (Value stack direction other)

structure Item where
  data : Value
  pick : Bool
  base : Bool
  active : Bool
  deriving DecidableEq, Repr

namespace Item

def project (x : Item) : Poly.Record := ⟨x.data,x.pick,true⟩
def clock (x : Item) := x.base && x.active
def extra (x : Item) := !x.base && x.active
def bit (x : Item) := Poly.picked x.project

def choose (x : Item) (q : ℕ) := {x with pick := keep true x.pick q}
def tick (x : Item) (q : ℕ) :=
  if x.base then {x with active := keep true x.active q} else x
def count (x : Item) (q : ℕ) :=
  if x.base then x else {x with active := keep false x.active q}

def promote (full : Bool) (x : Item) := {x with base := x.base || full, active := true}
def used (x : Item) := ((Poly.spend x.project).data,x.base)

end Item

abbrev Memory := List (Value × Bool)

def init (d : Dir) (z : Value × Bool) : Item := ⟨z.1,(z.1.readAt d).isSome,z.2,true⟩

inductive Stage
  | pick | check | count | promote | pop
  deriving DecidableEq, Repr

structure Control (Q : Type) where
  state : Q
  read : Bool
  stage : Stage
  deriving DecidableEq, Repr

open Stage

def signal : Stage → Item → Bool
  | .pick => Item.pick
  | .check => Item.clock
  | .count | .promote => Item.extra
  | .pop => Item.bit

def stages : List Stage := [.pick,.check,.count,.promote,.pop]

def items := Poly.values.flatMap fun v => [false,true].flatMap fun a =>
  [false,true].flatMap fun b => [false,true].map fun c => Item.mk v a b c

theorem items_all (x : Item) : x ∈ items := by
  rcases x with ⟨v,a,b,c⟩
  have hv : v ∈ Poly.values := by
    cases v with
    | spent => decide
    | bit d y => cases d <;> cases y <;> decide
  exact mem_flatMap.mpr ⟨v,hv,mem_flatMap.mpr ⟨a,by cases a <;> decide,
    mem_flatMap.mpr ⟨b,by cases b <;> decide,mem_map.mpr ⟨c,by cases c <;> decide,rfl⟩⟩⟩⟩

variable {Q : Type} (M : Binary.Machine Q)

def stop (s : Control Q) : Option Bool :=
  if s.stage = .pick ∧ M.table s.state s.read = none then some s.read else none

def next (s : Control Q) (p : ℕ) : Control Q :=
  match s.stage with
  | .pick => {s with stage := check}
  | .check => {s with stage := if p = 1 then promote else count}
  | .count => {s with stage := pick}
  | .promote => {s with stage := .pop}
  | .pop => ⟨((M.table s.state s.read).map Binary.Action.next).getD s.state,decide (p%2 = 1),pick⟩

def dest (s : Control Q) (p : ℕ) :=
  direction M (next M s p).state (next M s p).read

def fresh (a : Binary.Action Q) : Value × Bool := (.bit (other a.move) a.write,false)

def insert (s : Control Q) (p : ℕ) : Option Item :=
  if s.stage = .pop then (M.table s.state s.read).map fun a => init (dest M s p) (fresh a)
  else none

def edit (s : Control Q) (x : Item) (q p : ℕ) : Item :=
  match s.stage with
  | .pick => x.choose q
  | .check => x.tick q
  | .count => x.count q
  | .promote => x.promote (decide (p = 3))
  | .pop => init (dest M s p) x.used

def machine : Controller (Control Q) Item where
  states := M.states.flatMap fun q => [false,true].flatMap fun b =>
    stages.map fun s => ⟨q,b,s⟩
  covers := by
    rintro ⟨q,b,s⟩
    exact mem_flatMap.mpr ⟨q,M.covers _,mem_flatMap.mpr
      ⟨b,by cases b <;> decide,mem_map.mpr ⟨s,by cases s <;> decide,rfl⟩⟩⟩
  values := items
  contains := items_all
  stop := stop M
  signal := fun s => signal s.stage
  next := next M
  push := insert M
  edit := edit M

abbrev Token (Q : Type) := Slot (Control Q) Item

def table [DecidableEq Q] := (machine M).rules

end UTMs.Binary14.Solo

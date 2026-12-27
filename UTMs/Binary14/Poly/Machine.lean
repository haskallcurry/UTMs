module

public import UTMs.Binary14.Parity.Execute

/-!
# A parity controller for a binary Turing machine

Store the two stacks as a single list of records, newest first. Each
record is live on the left, live on the right, or spent. Append a clock
of power-of-two length. Each successful source step spends at most one
record and puts one record in front.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List Parity

inductive Value
  | spent
  | bit (side : Dir) (value : Bool)
  deriving DecidableEq, Repr

def Value.readAt (d : Dir) : Value → Option Bool
  | .spent => none
  | .bit e b => if d = e then some b else none

def Value.value : Value → Bool
  | .spent => false
  | .bit _ b => b

def other : Dir → Dir | .left => .right | .right => .left

structure Record where
  data : Value
  pick : Bool
  size : Bool
  deriving DecidableEq, Repr

inductive Cell
  | record (x : Record)
  | timer (b : Bool)
  deriving DecidableEq, Repr

inductive Stage
  | check | choose | count | pop | push
  deriving DecidableEq, Repr

structure Control (Q : Type) where
  state : Q
  read : Bool
  stage : Stage
  deriving DecidableEq, Repr

open Stage Cell

def init (d : Dir) (x : Value) : Record := ⟨x,(x.readAt d).isSome,true⟩

def stack (d : Dir) (w : List Value) := w.filterMap (Value.readAt d)

def row (m : List Record) (t : List Bool) := m.map record ++ t.map timer

theorem row_length (m : List Record) (t : List Bool) : (row m t).length = m.length + t.length := by
  simp [row]

def keep (want before flag : Bool) := flag && (before == want)

def chooseOne (r : Record) (before : Bool) := { r with pick := keep false before r.pick }
def countOne (r : Record) (before : Bool) := { r with size := keep true before r.size }

def spend (r : Record) := if r.pick then Record.mk .spent false r.size else r

def signal : Stage → Cell → Bool
  | .check, .timer b => b
  | .choose, .record r => r.pick
  | .count, .record r => r.size
  | .pop, .record r => r.pick && r.data.value
  | .push, .record r => r.size
  | _, _ => false

def stages : List Stage := [.check,.choose,.count,.pop,.push]
def values : List Value := [.spent,.bit .left false,.bit .left true,.bit .right false,.bit .right true]

def cells : List Cell :=
  timer false :: timer true ::
  values.flatMap fun x => [false,true].flatMap fun p =>
    [false,true].map fun b => record ⟨x,p,b⟩

theorem cells_all (x : Cell) : x ∈ cells := by
  cases x with
  | timer b => cases b <;> decide
  | record r =>
    rcases r with ⟨v,p,b⟩
    have hv : v ∈ values := by
      cases v with
      | spent => decide
      | bit d y => cases d <;> cases y <;> decide
    exact mem_cons_of_mem _ (mem_cons_of_mem _ (mem_flatMap.mpr
      ⟨v,hv,mem_flatMap.mpr ⟨p,by cases p <;> decide,mem_map.mpr ⟨b,by cases b <;> decide,rfl⟩⟩⟩))

variable {Q : Type} (M : Binary.Machine Q)

/-- The default is relevant only when the machine is about to stop. -/
def direction (q : Q) (b : Bool) := ((M.table q b).map Binary.Action.move).getD .left

def stop (s : Control Q) : Option Bool :=
  if s.stage = check ∧ M.table s.state s.read = none then some s.read else none

def next (s : Control Q) (p : Bool) : Control Q :=
  match s.stage with
  | .check => {s with stage := if p then .pop else .choose}
  | .choose => {s with stage := count}
  | .count => {s with stage := check}
  | .pop => ⟨((M.table s.state s.read).map Binary.Action.next).getD s.state,p,.push⟩
  | .push => {s with stage := check}

def pushed (a : Binary.Action Q) : Record := ⟨.bit (other a.move) a.write,false,false⟩

def insert (s : Control Q) (_ : Bool) : Option Cell :=
  if s.stage = .pop then (M.table s.state s.read).map fun a => record (pushed a)
  else none

def edit (s : Control Q) (x : Cell) (b p : Bool) : Cell × Option Cell :=
  match s.stage,x with
  | .check, .timer v => (timer (keep false b v),none)
  | .choose, .record r => (record (chooseOne r b),none)
  | .count, .record r => (record (countOne r b),none)
  | .pop, .record r => (record (spend r),none)
  | .push, .record r => (record (init (direction M s.state s.read) r.data),none)
  | .push, .timer _ => (timer true,if p then some (timer true) else none)
  | _, _ => (x,none)

def machine : Controller (Control Q) Cell where
  states := M.states.flatMap fun q => [false,true].flatMap fun b =>
    stages.map fun s => ⟨q,b,s⟩
  covers := by
    rintro ⟨q,b,s⟩
    exact mem_flatMap.mpr ⟨q,M.covers _,mem_flatMap.mpr
      ⟨b,by cases b <;> decide,mem_map.mpr ⟨s,by cases s <;> decide,rfl⟩⟩⟩
  values := cells
  contains := cells_all
  stop := stop M
  signal := fun s => signal s.stage
  next := next M
  push := insert M
  edit := edit M

end UTMs.Binary14.Poly

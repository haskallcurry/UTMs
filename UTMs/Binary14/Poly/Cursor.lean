module

public import UTMs.Binary14.Poly.Packets

/-!
# An exact packet clock driven by the source

Keep the two stack lengths alongside the source configuration. This
avoids walking either stack while calculating the cost of a move.
The position in the four-position machine is predicted as well.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

variable {Q : Type}

structure Widths where
  left : ℕ
  right : ℕ
  deriving Repr, DecidableEq

def widths (c : Binary.Config Q) : Widths := ⟨c.tape.left.length,c.tape.right.length⟩

def Widths.get (w : Widths) : Dir → ℕ
  | .left => w.left
  | .right => w.right

def Widths.move (w : Widths) : Dir → Widths
  | .left => ⟨w.left-1,w.right+1⟩
  | .right => ⟨w.left+1,w.right-1⟩

theorem widths_get (c : Binary.Config Q) (d : Dir) : (widths c).get d = towards d c :=
  by cases d <;> rfl

theorem widths_move (c : Binary.Config Q) (a : Binary.Action Q) :
    (widths c).move a.move = widths (Binary.execute c.tape a) := by
  rcases a with ⟨x,d,q⟩
  cases d <;> simp [widths,Widths.move,Binary.execute,Tape.move,Tape.atLeft,Tape.atRight]

structure Cursor (Q : Type) where
  source : Binary.Config Q
  sides : Widths
  steps : ℕ
  records : ℕ
  packets : ℕ
  phase : Bool
  deriving Repr, DecidableEq

def begin (c : Binary.Config Q) : Cursor Q := ⟨c,widths c,0,size c,0,false⟩

namespace Cursor

def advance (r : Cursor Q) (a : Binary.Action Q) : Cursor Q :=
  let d := Binary.execute r.source.tape a
  let bill := amount r.records (r.sides.get a.move) d.tape.read
  let p := carry r.records
  ⟨d,r.sides.move a.move,r.steps+1,r.records+1,
    r.packets + (2*r.phase.toNat + bill - 2*p.toNat),p⟩

def finalCount (r : Cursor Q) :=
  r.packets + (2*r.phase.toNat + cleanup r.records r.source.tape.read)

variable {M : Binary.Machine Q} [DecidableEq Q] {c : Binary.Config Q} {r : Cursor Q}

structure Valid (M : Binary.Machine Q) (c : Binary.Config Q) (r : Cursor Q) : Prop where
  source : runFor M.step r.steps c = some r.source
  sizes : r.sides = widths r.source
  records : r.records = size c + r.steps
  packet : ∃ w, Stores r.source w ∧ w.length = r.records ∧
    runFor (target M).rules.tick r.packets (initial M c) =
      some (config M r.source w r.phase)

theorem load_valid (M : Binary.Machine Q) (c : Binary.Config Q) : Valid M c (begin c) :=
  ⟨rfl,rfl,rfl,_,load_stores c,load_size c,rfl⟩

theorem Valid.next {a : Binary.Action Q} (h : Valid M c r) (ha : M.fetch r.source = some a) :
    Valid M c (r.advance a) ∧ r.packets < (r.advance a).packets := by
  have he : M.step r.source = some (Binary.execute r.source.tape a) :=
    by rw [Binary.Machine.step,ha]; rfl
  obtain ⟨w,hw,hl,hr⟩ := h.packet
  obtain ⟨v,hv,hlv,n,hn,_,_,hc,hk⟩ := one M hw he r.phase
  have hd : direction M r.source.state r.source.tape.read = a.move := by
    change M.table _ _ = _ at ha
    rw [direction,ha]; rfl
  rw [hl,increment,hd] at hc
  rw [hl] at hk hlv
  have hp : (r.advance a).packets = r.packets + n := by
    simp only [advance,h.sizes,widths_get]; omega
  refine ⟨⟨?_,?_,?_,v,hv,hlv,?_⟩,by omega⟩
  · rw [advance]
    dsimp only
    rw [runFor_add,h.source,Option.bind_some,runFor,he]
    rfl
  · exact (congrArg (fun w : Widths => w.move a.move) h.sizes).trans (widths_move _ _)
  · change r.records+1 = size c + (r.steps+1)
    rw [h.records,Nat.add_assoc]
  · rw [hp,runFor_add,hr,Option.bind_some,hk]; rfl

theorem Valid.halt (h : Valid M c r) (hs : M.step r.source = none) :
    runFor (target M).rules.tick r.finalCount (initial M c) = some ⟨3,[]⟩ := by
  obtain ⟨w,_,hl,hr⟩ := h.packet
  obtain ⟨k,_,_,he,hk⟩ := finish M w r.phase hs
  rw [finalCount,← hl,← he,runFor_add,hr,Option.bind_some,hk]

end Cursor

end UTMs.Binary14.Poly

module

public import UTMs.Binary14.Readback.Trace
public import UTMs.Binary14.Poly.Fast

/-!
# Recovering the state, tape and next checkpoint

Take the first of every four slots. Filter the resulting records by
side for the two halves of the tape. Candidate marks already specify
the destination stack and therefore its length and its first bit.
These determine the distance to the next checkpoint without using
the source transition table.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List Parity

abbrev Token (Q : Type) := Slot (Letter (Control Q) Cell)
abbrev Frame (Q : Type) := Binary.Config Q × ℕ

variable {Q : Type}

def recordAt : Token Q → Option Record
  | .live (.body _ (.record r)) (.scan i) => if i = 0 then some r else none
  | _ => none

def headAt : Token Q → Option (Q × Bool × Bool)
  | .live (.head s p) _ => some (s.state,s.read,p)
  | _ => none

def selected (m : List Record) := (m.filter Record.pick).map fun r => r.data.value

/-- Packet count to the next source checkpoint, assuming the source
continues. At a halt this count is beyond the end of cleanup. -/
def distance (p : Bool) (n : ℕ) (xs : List Bool) :=
  2*p.toNat + amount n xs.length (xs.headD false) - 2*(carry n).toNat

def assemble (h : Q × Bool × Bool) (m : List Record) : Frame Q :=
  let v := content m
  (⟨h.1,stack .left v,h.2.1,stack .right v⟩,distance h.2.2 m.length (selected m))

def decode (xs : List (Token Q)) :=
  (xs.head?.bind headAt).map fun h => assemble h (xs.filterMap recordAt)

theorem selected_init (d : Dir) (w : List Value) :
    selected (w.map (init d)) = stack d w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [map_cons,stack_cons,selected,filter_cons]
    cases x with
    | spent => simpa [selected,init,Value.readAt] using ih
    | bit e b =>
      by_cases h : d = e <;> simp [selected,init,Value.readAt,h,Value.value] at ih ⊢ <;> exact ih

theorem read_row (s : Control Q) (p : Bool) (m : List Record) (t : List Bool) :
    ((Controller.start p s (row m t)).data.filterMap recordAt) = m := by
  have ht : (((t.map Cell.timer).map (Letter.body s)).flatMap Gate.start).filterMap recordAt = [] := by
    induction t with
    | nil => rfl
    | cons b t ih => exact ih
  simp only [Controller.start,Gate.initial,Controller.row,row,map_append,
    flatMap_cons,flatMap_append,filterMap_append,ht,append_nil]
  change (((m.map Cell.record).map (Letter.body s)).flatMap Gate.start).filterMap recordAt = m
  induction m with
  | nil => rfl
  | cons r m ih =>
    exact congrArg (r :: ·) ih

variable (M : Binary.Machine Q)

def sideTape (c : Binary.Config Q) : Dir → List Bool
  | .left => c.tape.left
  | .right => c.tape.right

def jump (c : Binary.Config Q) (n : ℕ) (p : Bool) :=
  let d := direction M c.state c.tape.read
  distance p n (sideTape c d)

theorem read_config {c : Binary.Config Q} {w : List Value} (hs : Stores c w) (p : Bool) :
    decode (config M c w p).data = some (c,jump M c w.length p) := by
  let d := direction M c.state c.tape.read
  have h : (config M c w p).data.head?.bind headAt = some (c.state,c.tape.read,p) := rfl
  have hv : content (w.map (init d)) = w := by simp [content,Function.comp_def,init]
  have hw : (sideTape c d) = stack d w :=
    by unfold d; cases direction M c.state c.tape.read <;> first | exact hs.1 | exact hs.2
  rw [decode,h,config,memory,beginRow,read_row,Option.map_some,assemble,selected_init,length_map]
  dsimp only [jump]
  rw [hv,hw,← hs.1,← hs.2]

end UTMs.Binary14.Poly

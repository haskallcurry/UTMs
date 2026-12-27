module

public import UTMs.Binary14.Machine
public import Mathlib.Data.Fintype.Sum

/-!
# Twelve ways to remove a bit from the queue

Keep the other 25 entries of the binary table fixed. A route is named
after the direction and destination of C on one. Its argument chooses
the return state of F on one. Only the last route changes F on zero.
-/

@[expose] public section

namespace UTMs.Binary14

open State

inductive Return
  | viaC | viaL | viaM
  deriving DecidableEq, Repr, Fintype

inductive Route
  | ll (r : Return)
  | rl (r : Return)
  | lm (toM : Bool)
  | rm (toM : Bool)
  | lf (toM : Bool)
  deriving DecidableEq, Repr, Fintype

namespace Route

def mark : Route → Bool
  | .lf _ => true
  | _ => false

def dest : Route → State
  | .ll .viaC | .rl .viaC => C
  | .ll .viaL | .rl .viaL => L
  | .ll .viaM | .rl .viaM => M
  | .lm b | .rm b | .lf b => if b then M else L

def turn : Route → Binary.Action State
  | .ll _ => ⟨true, .left, L⟩
  | .rl _ => ⟨true, .right, L⟩
  | .lm _ => ⟨true, .left, M⟩
  | .rm _ => ⟨true, .right, M⟩
  | .lf _ => ⟨true, .left, F⟩

def patch (z : Bool) (f c : Binary.Action State) : Binary.Machine State :=
  { machine with table := fun q b => match q,b with
      | F, false => right z C
      | F, true => some f
      | C, true => some c
      | _, _ => table q b }

def tm (p : Route) := patch p.mark ⟨false, .left, p.dest⟩ p.turn

theorem original : tm (.ll .viaC) = machine := by
  have he : (tm (.ll .viaC)).table = table := by
    funext q b
    cases q <;> cases b <;> rfl
  change Binary.Machine.mk machine.states machine.covers (tm (.ll .viaC)).table = _
  rw [he]; rfl

theorem count : Fintype.card Route = 12 := by decide

theorem distinct : Function.Injective tm := by
  have hi : Function.Injective (fun p : Route => (p.dest,p.turn)) := by
    rintro a b h
    cases a <;> cases b <;> rename_i x y <;> cases x <;> cases y <;>
      first | rfl | cases h
  intro p q he
  apply hi
  have hf := congrArg (fun t : Binary.Machine State => t.table F true) he
  have hc := congrArg (fun t : Binary.Machine State => t.table C true) he
  change some (Binary.Action.mk false .left p.dest) = some (Binary.Action.mk false .left q.dest) at hf
  exact Prod.ext (congrArg Binary.Action.next (Option.some.inj hf)) (Option.some.inj hc)

theorem halt (p : Route) (x : Config) :
    p.tm.step x = none ↔ x.state = C ∧ x.tape.read = false := by
  rcases x with ⟨q,l,b,r⟩
  cases q <;> cases b <;> simp [tm,patch,Binary.Machine.step,Binary.Machine.fetch,table,left,right]

end Route

end UTMs.Binary14

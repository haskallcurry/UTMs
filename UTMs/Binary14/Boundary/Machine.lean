module

public import UTMs.Binary14.Routes.Machine
public import UTMs.Binary14.Watch
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Option

/-!
# Changing the return from the left end of the program

Ten tables halt on the last one of the gap. Two other tables cross
three cells farther right and halt on a zero. The same transition that
recognizes the end of the queue also helps start the program reader.
-/

@[expose] public section

namespace UTMs.Binary14.Boundary

open State

inductive Turn
  | lv | rv0 | rv1 | rx0 | rx1
  deriving DecidableEq, Repr, Fintype

inductive Edge
  | tip (turn : Turn) (toM : Bool)
  | past (viaX : Bool)
  deriving DecidableEq, Repr, Fintype

/-- Include the original transition table for comparing executions. -/
abbrev Mode := Option Edge

def stopBit : Mode → Bool
  | some (.tip _ _) => true
  | _ => false

def extra : Mode → ℕ
  | some (.past _) => 1
  | _ => 0

def rise : Mode → ℕ
  | some (.tip .lv _) | some (.tip .rv1 _) | some (.tip .rx1 _) => 2
  | _ => 1

def leave : Mode → State
  | none => C
  | some (.tip _ true) => M
  | _ => L

def turn : Turn → Option (Binary.Action State)
  | .lv => left true V
  | .rv0 => right false V
  | .rv1 => right true V
  | .rx0 => right false X
  | .rx1 => right true X

def code (p : Mode) : State → Bool → Option (Binary.Action State)
  | C, false => match p with
    | some (.tip t _) => turn t
    | _ => none
  | C, true => match p with
    | none => left true L
    | some (.past x) => left true (if x then X else V)
    | _ => none
  | F, false => match p with
    | none => right false C
    | some (.past _) => right true Y
    | _ => right false M
  | F, true => left false (leave p)
  | M, false => match p with
    | some (.past _) => right false F
    | _ => left true Y
  | Y, false => match p with
    | none => right false U
    | some (.past x) => right x C
    | some (.tip .rx0 _) | some (.tip .rx1 _) => left true C
    | some (.tip _ _) => left false C
  | Y, true => match p with
    | some (.past _) => left true F
    | _ => right true F
  | q, b => table q b

def tm (p : Mode) := { machine with table := code p }

theorem original : tm none = machine := by
  have he : code none = table := by
    funext q b
    cases q <;> cases b <;> rfl
  rw [tm, he]; rfl

theorem halt (p : Mode) (x : Config) :
    (tm p).step x = none ↔ x.state = C ∧ x.tape.read = stopBit p := by
  rcases x with ⟨q,l,b,r⟩
  have h : ∀ (s : Mode) (y : State) (z : Bool),
      code s y z = none ↔ y = C ∧ z = stopBit s := by decide
  simp only [Binary.Machine.step, Binary.Machine.fetch, Option.map_eq_none_iff, tm]
  exact h p q b

abbrev Choice := Sum Route Edge

def select : Choice → Binary.Machine State
  | .inl r => r.tm
  | .inr p => tm (some p)

def mode : Choice → Mode
  | .inl _ => none
  | .inr p => some p

theorem count : Fintype.card Choice = 24 := by decide

private def key (T : Binary.Machine State) :=
  [T.table C false, T.table C true, T.table F false, T.table F true, T.table M false]

theorem distinct : Function.Injective select := by
  have he : ∀ x y, key (select x) = key (select y) → x = y := by decide
  exact fun x y h => he x y (congrArg key h)

theorem instruction (p : Choice) (x : Config) :
    (select p).step x = none ↔ x.state = C ∧ x.tape.read = stopBit (mode p) := by
  cases p with
  | inl r => exact r.halt _
  | inr e => exact halt _ _

end UTMs.Binary14.Boundary

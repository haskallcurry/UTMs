import UTMs.FourFive.Example

/-!
Run with `lake env lean --run tools/Table45.lean`. With two extra
arguments, run the given tape word for at most that many transitions.
The head is on the blank to the immediate left of the word.
-/

open UTMs UTMs.FourFive

def showState : State → String
  | .A => "A"
  | .B => "B"
  | .C => "C"
  | .D => "D"

def digit : Sym → Char
  | .blank => '0'
  | .low false => '1'
  | .low true => '2'
  | .high false => '3'
  | .high true => '4'

def parseDigit : Char → Option Sym
  | '0' => some .blank
  | '1' => some (.low false)
  | '2' => some (.low true)
  | '3' => some (.high false)
  | '4' => some (.high true)
  | _ => none

def showRule (q : State) (x : Sym) : String :=
  let a := table q x
  match a.next with
  | none => "---"
  | some r => String.singleton (digit a.write) ++
      (if a.move = .left then "L" else "R") ++ showState r

def showTable : String :=
  let syms := [Sym.blank, .low false, .low true, .high false, .high true]
  String.intercalate "_" ([State.A,.B,.C,.D].map fun q => String.join (syms.map (showRule q)))

def run (n : Nat) (c : Config) : Nat → String
  | 0 => if step c |>.isNone then s!"Halt {n}  Threes {measure c.tape}" else s!"Limit {n}"
  | m+1 => match step c with
    | none => s!"Halt {n}  Threes {measure c.tape}"
    | some y => run (n+1) y m

def main (args : List String) : IO Unit := do
  match args with
  | [] =>
    IO.println showTable
    IO.println (String.ofList (Example.sample.map digit))
    IO.println (run 0 (start Example.sample) 426)
  | [w,n] =>
    let some bs := w.toList.mapM parseDigit | throw (IO.userError "Expected symbols 0 to 4")
    let some limit := n.toNat? | throw (IO.userError "Expected a natural number")
    IO.println (run 0 (start bs) limit)
  | _ => throw (IO.userError "Usage  lake env lean --run tools/Table45.lean [WORD LIMIT]")

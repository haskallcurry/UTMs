import UTMs.Binary13.Example

/-!
Run with `lake env lean --run tools/Table13.lean`. An optional binary
word and step limit run the actual table starting on the first bit.
-/

open UTMs UTMs.Binary13

def name : State → String
  | .A => "A"
  | .B => "B"
  | .D => "D"
  | .F => "F"
  | .I => "I"
  | .J => "J"
  | .L => "L"
  | .M => "M"
  | .P => "P"
  | .U => "U"
  | .V => "V"
  | .W => "W"
  | .X => "X"

def digit (x : Bool) := if x then '1' else '0'

def showRule (q : State) (x : Bool) : String :=
  match table q x with
  | none => "---"
  | some a => String.singleton (digit a.write) ++
      (if a.move = .left then "L" else "R") ++ name a.next

def run (n : Nat) (c : Config) : Nat → String
  | 0 => if (step c).isNone then s!"Halt {n}" else s!"Limit {n}"
  | m+1 => match step c with
    | none => s!"Halt {n}"
    | some y => run (n+1) y m

def main (args : List String) : IO Unit := do
  match args with
  | [] =>
    IO.println (String.join (machine.states.map name))
    IO.println (String.intercalate "_" (machine.states.map fun q => showRule q false ++ showRule q true))
    for w in [Example.sample,Example.cyclic] do
      IO.println (String.ofList (w.map digit))
      IO.println (run 0 (start w) 1200)
  | [w,n] =>
    unless w.toList.all (fun c => c == '0' || c == '1') do
      throw (IO.userError "Expected bits 0 or 1")
    let some limit := n.toNat? | throw (IO.userError "Expected a natural number")
    IO.println (run 0 (start (Example.bits w)) limit)
  | _ => throw (IO.userError "Usage  lake env lean --run tools/Table13.lean [WORD LIMIT]")

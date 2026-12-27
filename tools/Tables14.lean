import UTMs.Binary14.Boundary.Example

/-! Print the transition tables used by the universality proofs in
the same format as the C++ search. Run with lake env lean --run. -/

open UTMs UTMs.Binary14 UTMs.Binary14.Boundary

private def allTables : List Choice :=
  Route.Search.catalog.map Sum.inl ++
    [Turn.lv, Turn.rv0, Turn.rv1, Turn.rx0, Turn.rx1].flatMap
      (fun t => [Sum.inr (.tip t false), Sum.inr (.tip t true)]) ++
    [.inr (.past false), .inr (.past true)]

example : allTables.length = 24 ∧ ∀ p : Choice, p ∈ allTables := by decide

private def letter (q : State) := "ABCDFIJLMUVWXY".toList[machine.states.idxOf q]?.getD '?'

private def action : Option (Binary.Action State) → String
  | none => "---"
  | some a => String.ofList [if a.write then '1' else '0',
      if a.move = .left then 'L' else 'R', letter a.next]

def main : IO Unit := do
  for p in allTables do
    let row := fun q => String.singleton (letter q) ++ "=" ++
      action ((select p).table q false) ++ action ((select p).table q true)
    IO.println (String.intercalate " " (machine.states.map row))

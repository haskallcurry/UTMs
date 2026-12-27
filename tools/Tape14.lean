import UTMs.Binary14.Fixed.Access
import UTMs.Binary14.Fixed.Trace

/-! Inspect a window of the compiled input without constructing the full tape. -/

open UTMs UTMs.Binary14
open UTMs.Binary14.Counter

namespace Tape14

open UTMs.Binary14.Access

/-- Slow comparison using the actual word compiler, skipping only the
initial run of idle pairs in each site. -/
def direct (H : Nat) (ws : List (List Bool)) (k : Nat) : Bool := Id.run do
  let mut a := 0
  let x := k/H
  let y := (k%H)/2
  let mut result := false
  for w in ws do
    -- Start with the parity contribution of all H idle D commands.
    let old := k%2 == 1 && covers a x
    if y == H/2-1 && old then result := !result
    let mut i := H/2-w.length
    for b in w do
      if covers i y then
        if old then result := !result
        if covers (a+1) x then result := !result
        if k%2 == 0 && covers (if b then a else a+1) x then result := !result
      a := a+1
      i := i+1
    a := a+1
  return result

def toyTable : Table (Fin 3) where
  letters := List.finRange 3
  covers := List.mem_finRange
  move i := if i == 0 then .up else if i == 1 then .down else .same
  write i q t := ⟨(i.val+q+2*t)%3, by omega⟩

def checkMasks : IO Unit := do
  for m in [:16] do
    for d in [:16] do
      for x in [:16] do
        for y in [:16] do
          let r := ((List.range m).filter fun i => (i &&& y) == 0 && ((i+d) &&& x) == 0).length % 2 == 1
          unless count m d x y == r do
            throw (IO.userError s!"parity mismatch {m} {d} {x} {y}")
  IO.println "65536 carry tests passed"
  let T := toyTable
  let L := shape T
  let read := groups T
  let prog := T.program
  IO.println s!"{T.samples} sites, {L.S*L.H} raw command bits"
  let mut state := 15625
  let mut trues := 0
  for i in [:120] do
    state := (state*1664525+1013904223)%2^32
    let x := if i < 10 then i else if i < 20 then L.S-1-(i-10) else (state%L.S) >>> (i%10)
    state := (state*1664525+1013904223)%2^32
    let y := if i < 10 then i/2 else if i < 20 then L.H/2-1 else (state%(L.H/2)) >>> (i%11)
    for t in [:2] do
      let k := x*L.H + 2*y+t
      let r := direct L.H prog k
      trues := trues+r.toNat
      unless bit L (even L read) k == r do
        throw (IO.userError s!"packing mismatch {x} {y} {t}, expected {r}")
  IO.println s!"240 direct table tests passed, including {trues} ones"

/-! ## Source machine and data -/

def role : Binary.Kind → Nat
  | .header => 0
  | .L => 1
  | .R => 2
  | .trailer => 3

def letterId {Q} (ordinal : Q → Nat) : Binary.Letter Q → Nat
  | .dummy => 0
  | .stop => 1
  | .main q b k => 2 + 20*ordinal q + 5*role k + b.toNat
  | .broadcast q k => 2 + 20*ordinal q + 5*role k + 2
  | .reset q b k => 2 + 20*ordinal q + 5*role k + 3 + b.toNat

/-- Index in the alphabet of the output compiler. Checked against the
entire Lean enumeration every time the source is loaded. -/
def itemId {Q} (ordinal : Q → Nat) : Result.Item (Binary.Letter Q) → Nat
  | .delay d => d.val
  | .large x k i => 19 + 1448*letterId ordinal x + 36*k.val + i.val
  | .small e s i => 19 + 1448*letterId ordinal e.letter + 1296 +
      19*(4*e.long.toNat+2*e.marked.toNat+s.toNat) + i.val

def parseAction (n : Nat) (cs : List Char) : IO (Option (Binary.Action (Fin n))) := do
  if cs == ['-', '-', '-'] then return none
  let [b, d, q] := cs | throw (IO.userError "Each action takes three characters.")
  let dir ← match d with
    | 'L' => pure Dir.left
    | 'R' => pure Dir.right
    | _ => throw (IO.userError "Use L or R as the direction.")
  unless b == '0' || b == '1' do throw (IO.userError "Write either 0 or 1.")
  let v := q.toNat - 'A'.toNat
  if h : v < n then
    if 'A' ≤ q then return some ⟨b == '1', dir, ⟨v,h⟩⟩
  throw (IO.userError s!"Unknown destination {q}.")

def parseSource (table tape : String) : IO Input := do
  let rows := table.splitOn "_"
  let n := rows.length
  if hn : 0 < n then
    if n > 26 then throw (IO.userError "Use at most 26 source states, named A to Z.")
    let mut actions := #[]
    for row in rows do
      unless row.length == 6 do throw (IO.userError "Use six characters for each state.")
      actions := actions.push (← parseAction n (row.toList.take 3))
      actions := actions.push (← parseAction n (row.toList.drop 3))
    let M : Binary.Machine (Fin n) :=
      ⟨List.finRange n, List.mem_finRange, fun q b => actions.getD (2*q.val+b.toNat) none⟩
    let (left, right) ← match tape.splitOn "@" with
      | [r] => pure ("",r)
      | [l,r] => pure (l,r)
      | _ => throw (IO.userError "Use at most one @ immediately before the scanned bit.")
    unless (left ++ right).toList.all (fun c => c == '0' || c == '1') do
      throw (IO.userError "Enter a binary source tape.")
    let bits (w : String) := w.toList.map (· == '1')
    return Access.prepare M ⟨⟨0,hn⟩, Tape.atRight false (bits left).reverse (bits right)⟩ (itemId Fin.val)
  throw (IO.userError "The source needs a start state.")

def anchors (s : Input) : List (String × Int) :=
  let data := s.marker+1
  [("start",0), ("row",2*s.H), ("delimiter",s.program), ("marker",s.marker),
    ("data",data), ("header",s.header), ("phase",s.phase), ("end",s.total)]

def locate (s : Input) (str : String) (extra : List (String × Int) := []) : Option Int := do
  if let some i := str.toInt? then return i
  for (name, pos) in anchors s ++ extra do
    if str == name then return pos
    if str.startsWith (name ++ "+") then
      return pos + Int.ofNat (← (str.drop (name.length+1)).toString.toNat?)
    if str.startsWith (name ++ "-") then
      return pos - Int.ofNat (← (str.drop (name.length+1)).toString.toNat?)
  none

def readWindow (s : Input) (i : Int) (n : Nat) : String := Id.run do
  let mut out := ""
  for j in [:n] do out := out.push (if s.cell (i+j) then '1' else '0')
  return out

def window (s : Input) (query : String) (extra : List (String × Int) := []) : IO Unit := do
  let (addr, count) ← match query.splitOn ":" with
    | [b] => pure (b,some 1)
    | [b,n] => pure (b,n.toNat?)
    | _ => throw (IO.userError "Use offset or offset:count.")
  let some i := locate s addr extra | throw (IO.userError s!"Bad address {addr}.")
  let some n := count | throw (IO.userError "The length must be a natural number.")
  IO.println s!"{query}  {readWindow s i n}"

def display (s : Input) (queries : List String) (extra : List (String × Int) := []) : IO Unit := do
  IO.println s!"{s.size} initial letters, {s.labels} packet labels"
  IO.println s!"{s.program} program cells, {s.total} cells including the trailing blank"
  for (name,n) in anchors s ++ extra do IO.println s!"{name}  {n}"
  for q in queries do window s q extra

def fixedId := itemId (fun q => Fixed.source.states.idxOf q)

def showFixed (k : Nat) (queries : List String) : IO Unit := do
  let bs := Fixed.inner k
  let inner := if bs.isEmpty then "(blank)" else String.ofList (bs.map (fun b => if b then '1' else '0'))
  IO.println s!"{k} copies, inner word {inner}"
  IO.println s!"First inner observation after {Fixed.events k (Fixed.ones k+2)} D0 events"
  display (Fixed.reader k fixedId) queries [("copies",Fixed.startCopies), ("suffix",Fixed.startSuffix k)]

def readNat (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "Use a natural number.")
  return n

def wrap (s : String) : IO Nat := do
  unless s.toList.all (fun c => c == '0' || c == '1') do
    throw (IO.userError "Enter a binary word for the fourteen-state machine.")
  return Result.Repeat.count (s.toList.map (· == '1'))

def checkFixed : IO Unit := do
  unless checkIndex fixedId 0 (Result.target Fixed.source).letters do
    throw (IO.userError "Unexpected fixed label numbering.")
  let six := Fixed.reader 6 fixedId
  let seven := Fixed.reader 7 fixedId
  unless six.program == 2^107 && six.total == 6756577699216462709977428084654085 &&
      seven.total == six.total + 324*2^101 && six.marker == six.program + 3 &&
      Fixed.startSuffix 6 == six.phase - 324*2^101 do
    throw (IO.userError "Unexpected fixed layout.")
  let address := 5956690170476585198839656970452992
  unless readWindow six address 12 == "111111111111" &&
      readWindow seven address 12 == "111101010101" &&
      readWindow six (six.program-8 : Nat) 20 == "10101011011011111111" do
    throw (IO.userError "Unexpected six- or seven-copy window.")
  unless (← wrap "11") == 223 && (← wrap "111010110110011") == 13803192319 &&
      Fixed.read 316670867268673384717127835661752866152143910510526467 == 1 do
    throw (IO.userError "Unexpected wrapper count or output.")
  for k in [:4096] do
    let m := Binary.number (Fixed.inner k)
    unless k+1 == 2^(Fixed.ones k) * (2*m+1) do
      throw (IO.userError s!"Copy count mismatch at {k}.")
  IO.println "4096 copy counts, six- and seven-copy windows and output readout verified"

def check : IO Unit := do
  checkMasks
  let seek ← parseSource "---1RA" "1"
  let stop ← parseSource "------" "1"
  unless seek.program == 2^91 && seek.size == 2 && seek.total == 718662878431390917712532209669 do
    throw (IO.userError "Unexpected one-state layout.")
  let atRule := 2426174754117307372384266881
  unless seek.cell atRule && !stop.cell atRule do
    throw (IO.userError "The packed bit distinguishing the two source rules is wrong.")
  for (addr, expected) in [("-4", "000010101010"), ("delimiter-8","101010110111"),
      ("marker-4","111101111111"), ("header-4","111101010101"), ("end-8","111111100000")] do
    let some i := locate seek addr | throw (IO.userError s!"Bad address {addr}.")
    unless readWindow seek i expected.length == expected do
      throw (IO.userError s!"Unexpected tape at {addr}.")
  let prepend ← parseSource "0LB1LB_1LC1LC_0RD1RD_------" "011"
  unless prepend.program == 2^99 && prepend.size == 8 && prepend.total == prepend.phase+1 do
    throw (IO.userError "Unexpected layout for twice plus one.")
  let both ← parseSource "---1RA" "11@001"
  unless both.size == 8 && both.total == both.phase+1 do
    throw (IO.userError "Source head position mismatch.")
  IO.println "Full tape windows, source-rule change and source head position verified"
  checkFixed

def usage := "lake exe tape14 TABLE TAPE [OFFSET[:COUNT] ...]\n\
  lake exe tape14 --fixed COPIES [OFFSET[:COUNT] ...]\n\
  lake exe tape14 --wrap WORD [OFFSET[:COUNT] ...]\n\
  lake exe tape14 --unwrap GAP\n\
  Example  lake exe tape14 ---1RA 1 start:16 delimiter-8:12 header:16 end-8:12\n\
  Each source row gives the actions on 0 and 1. Separate rows with _.\n\
  Use --- to halt. Start in A at @ or at the first bit when @ is absent.\n\
  An address can be an integer or a printed name with a signed offset.\n\
  --fixed reads the fixed universal tape. --wrap encodes a fourteen-state input.\n\
  --unwrap recovers the inner run length from the final gap of a --wrap input.\n\
  Use lake exe tape14 --check to run the finite cross-checks."

end Tape14

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--check"] => Tape14.check
    | ["--help"] => IO.println Tape14.usage
    | "--fixed" :: count :: queries => Tape14.showFixed (← Tape14.readNat count) queries
    | "--wrap" :: word :: queries => Tape14.showFixed (← Tape14.wrap word) queries
    | ["--unwrap",gap] => IO.println (Fixed.read (← Tape14.readNat gap))
    | table :: tape :: queries =>
      Tape14.display (← Tape14.parseSource table tape) queries
    | _ =>
      IO.eprintln Tape14.usage
      return 2
    return 0
  catch e =>
    IO.eprintln e
    return 1

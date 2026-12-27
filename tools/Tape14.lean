import UTMs.Binary14.Fixed.Access
import UTMs.Binary14.Fixed.Run
import UTMs.Binary14.Result.Run
import UTMs.Binary14.Motion.Run
import UTMs.Binary14.Readback.Last
import UTMs.Binary14.Reduce.Execute
import UTMs.Binary14.Dense.Run

/-! Inspect a tape window, run a source, or export a compact binary input. -/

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

structure Source where
  n : Nat
  machine : Binary.Machine (Fin n)
  config : Binary.Config (Fin n)

def Source.input (s : Source) := Access.prepare s.machine s.config (itemId Fin.val)

def parseSource (table tape : String) : IO Source := do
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
    return ⟨n,M,⟨⟨0,hn⟩, Tape.atRight false (bits left).reverse (bits right)⟩⟩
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

def showInner (k : Nat) : IO Unit := do
  let bs := Fixed.inner k
  let inner := if bs.isEmpty then "(blank)" else String.ofList (bs.map (fun b => if b then '1' else '0'))
  IO.println s!"{k} copies, inner word {inner}"
  IO.println s!"First inner observation after {Fixed.events k (Fixed.ones k+2)} D0 events"

def showFixed (k : Nat) (queries : List String) : IO Unit := do
  showInner k
  display (Fixed.reader k fixedId) queries [("copies",Fixed.startCopies), ("suffix",Fixed.startSuffix k)]

def readNat (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError "Use a natural number.")
  return n

def wrap (s : String) : IO Nat := do
  unless s.toList.all (fun c => c == '0' || c == '1') do
    throw (IO.userError "Enter a binary word for the fourteen-state machine.")
  return Result.Repeat.count (s.toList.map (· == '1'))

def simulated (t : Nat) := if t == 1 then "1 simulated step" else s!"{t} simulated steps"

def halt (t g e : Nat) : IO Unit := do
  IO.println s!"Halt after {simulated t}"
  IO.println s!"Target D0 events  {e}"
  IO.println s!"Target final gap  {g}"

def running (t : Nat) : IO Unit := do
  IO.println s!"Still running after {simulated t}. The next observation is guaranteed."

def runFixed (k limit : Nat) (wrapped : Bool) : IO Unit := do
  showInner k
  IO.println s!"Preamble steps  {Fixed.ones k + 2}"
  match Fixed.run k limit with
  | .running => running limit
  | .diverges t => IO.println s!"Diverges. The expanding sweep starts after {simulated t}."
  | .halts t g e =>
    halt t g e
    if wrapped then
      IO.println s!"Inner final gap  {Fixed.read g}"

def runSource (s : Source) (limit : Nat) : IO Unit := do
  match Result.run s.machine s.config limit with
  | .running => running limit
  | .halts t g e y =>
    halt t g e
    IO.println s!"Answer  {y}"

def compactSize (s : Source) : Nat :=
  Compact.size s.n (Compact.letters s.config) s.config.tape.read

def showSize (program cells : Nat) : IO Unit := do
  IO.println s!"{program} program cells, {cells} cells including the trailing blank"
  let pad := Compact.Buffer.padding cells
  let unit := if pad == 1 then "bit" else "bits"
  IO.println s!"{(cells+7)/8} bytes, {pad} padding {unit}"

def showCompact (s : Source) : IO Unit := do
  let T := Compact.target s.machine
  IO.println s!"{Compact.letters s.config} initial letters, {T.size} packet labels"
  showSize (2^(T.depth+1)) (compactSize s)

def writeTape (cells : Nat) (make : Unit → Compact.Image) (path : String) (limitMiB : Nat) :
    IO Unit := do
  let n := (cells+7)/8
  if n > limitMiB*2^20 then
    throw (IO.userError s!"Output exceeds {limitMiB} MiB. Supply a larger MiB limit after the path.")
  IO.FS.withFile path .writeNew fun file => do
    (make ()).emit file.write
    file.flush
  IO.println s!"Wrote {n} bytes to {path} in tape order, low bit first."

def exportCompact (s : Source) (path : String) (limitMiB : Nat) : IO Unit := do
  showCompact s
  writeTape (compactSize s) (fun _ => Compact.image s.machine s.config) path limitMiB

def runCompact (s : Source) (limit : Nat) (moves : Bool) : IO Unit := do
  match Compact.run s.machine s.config limit with
  | .running => running limit
  | .halts t g e y =>
    halt t g e
    IO.println s!"Answer  {y}"
    if moves then
      IO.println s!"Target head moves  {Motion.moves s.machine s.config t y}"

open Compact.Buffer in
def checkCompact : IO Unit := do
  let mut seed := 14
  for d in [:11] do
    for _ in [:10] do
      let mut w := []
      for _ in [:2^d] do
        seed := (seed*1664525+1013904223)%2^32
        w := (seed ≥ 2147483648 : Bool) :: w
      let raw := literal (pairs w)
      let actual := (raw.encodePairs d).finish
      let expected := pairs (Grill13.encode d w)
      unless unpack actual == expected ++ List.replicate (padding expected.length) false do
        throw (IO.userError s!"Prefix-XOR mismatch at depth {d}.")
  for i in [:16] do
    for j in [:16] do
      let a := List.replicate i true
      let b := List.replicate j false ++ [true,false]
      let im := Compact.Image.block (literal a) ++
        Compact.Image.rep i (Compact.Image.block (literal b))
      let w := a ++ copies i b
      unless unpack im.output == w ++ List.replicate (padding w.length) false do
        throw (IO.userError s!"Byte alignment mismatch at lengths {i}, {j}.")
  let s ← parseSource "---1LA" "1"
  let .running := Compact.run s.machine s.config 0 | throw (IO.userError "Unexpected early stop.")
  let .halts 1 g e 2 := Compact.run s.machine s.config 1 | throw (IO.userError "Expected two.")
  unless g == 129287847941 && e == 212125351937 && Compact.readGap g == 2 &&
      compactSize s == 963641351 do throw (IO.userError "Unexpected compact run.")
  unless Motion.moves s.machine s.config 1 2 == 118602810486822039202253 do
    throw (IO.userError "Unexpected number of head moves.")
  IO.println "110 prefix-XOR programs, 256 byte alignments and the compact example verified"

def checkRuns : IO Unit := do
  let .running := Fixed.run 6 12 | throw (IO.userError "Expected an unfinished run at step 12.")
  let .halts 13 gap events := Fixed.run 6 13 | throw (IO.userError "Expected six copies to halt.")
  unless gap == 343609882018787017487850831717742302549344518147 && Observe.fromD events == gap do
    throw (IO.userError "The six-copy measurements disagree.")
  let .running := Fixed.run 7 9 | throw (IO.userError "Unexpected early sweep detection.")
  let .diverges 10 := Fixed.run 7 10 | throw (IO.userError "Expected seven copies to diverge.")
  for (word,steps,g) in [("11",18,1), ("111010110110011",660,10), ("1010111010101011011010",456,7)] do
    let k ← wrap word
    let .halts t outer n := Fixed.run k steps | throw (IO.userError s!"Expected {word} to halt.")
    unless t == steps && Observe.fromD n == outer && Fixed.read outer == g do
      throw (IO.userError s!"Wrapped outcome mismatch for {word}.")
  let s ← parseSource "0LB1LB_1LC1LC_0RD1RD_------" "011"
  let .running := Result.run s.machine s.config 2 | throw (IO.userError "Unexpected early answer.")
  let .halts 3 outer n 13 := Result.run s.machine s.config 3 | throw (IO.userError "Expected 13.")
  unless Result.readGap outer == 13 && Result.oddPart (n-1)/32 == 7008397 do
    throw (IO.userError "The packet and D0 counts disagree.")
  IO.println "Source limits, divergence, D0 counts and exact output lengths verified"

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

/-- Delay materializing the program until the output size is known. -/
structure Reduced where
  before : Nat
  after : Nat
  scale : Nat
  cells : Nat
  make : Unit → Compact.Image

def numerical (s : Source) : Reduced :=
  let T := Compact.target s.machine
  let p := Reduce.Numeric.plan s.machine
  let a := (p.rules T).scale
  let n := Compact.letters s.config
  let g := Compact.bias (2^a) n
  let count := p.cells T g (4*n) (Compact.phase s.config.tape.read)
  ⟨T.size,p.last+1,a,count,fun _ => Reduce.Numeric.file s.machine p s.config⟩

def decision (s : Source) : Reduced :=
  let T := Reduce.Decision.table s.machine
  let p := Reduce.Decision.plan s.machine
  let n := Poly.size s.config
  let count := p.cells T 0 (4*(n+Poly.capacity n+1)) 0
  ⟨T.size,p.last+1,(p.rules T).scale,count,
    fun _ => p.image T (Poly.initial s.machine s.config) 0⟩

def solo (s : Source) : Reduced :=
  let T := Solo.table s.machine
  let p := Solo.plan s.machine
  let n := Solo.records (Poly.size s.config)
  let count := p.cells T 0 (4+n) 0
  ⟨T.size,p.last+1,(p.rules T).scale,count,
    fun _ => p.image T (Solo.initial s.machine s.config) 0⟩

def denseNumeric (s : Source) : Reduced :=
  let T := Compact.target s.machine
  let p := Reduce.Numeric.plan s.machine
  let b := Dense.book (p.rules T)
  let a := b.shape.scale
  let n := Compact.letters s.config
  let g := Compact.bias (2^a) n
  let q := Compact.phase s.config.tape.read
  ⟨T.size,p.last+1,a,Dense.length a g (4*n) q,
    fun _ => b.layout g q (Dense.Numeric.data s.machine s.config b)⟩

def denseDecision {Q α : Type} {M : Binary.Machine Q} (D : Dense.Decision M α)
    (c : Binary.Config Q) : Reduced :=
  let T := D.rules
  let b := Dense.book T
  let a := b.shape.scale
  ⟨D.table.size,T.size,a,Dense.length a 0 (D.initial c).data.length 0,
    fun _ => b.layout 0 0 (b.pack ((D.start c).data.map (Dense.mark T)))⟩

inductive Mode where
  | numerical | decision | solo

def Mode.returnsBit : Mode → Bool
  | .numerical => false
  | _ => true

def showReduced (a : Reduced) : IO Unit := do
  IO.println s!"{a.before} original packet labels, {a.after} retained classes"
  showSize (512*2^a.scale) a.cells

def runReduced (s : Source) (a : Reduced) (mode : Mode) (limit : Nat) : IO Unit := do
  let v := match mode with
    | .numerical => Reduce.Numeric.predict s.machine s.config a.scale limit
    | .decision => Reduce.Decision.predict s.machine s.config a.scale limit
    | .solo => Solo.predict s.machine s.config a.scale limit
  match v with
  | .running => IO.println s!"Still running after {simulated limit}."
  | .halts t g e y =>
    halt t g e
    let label := if mode.returnsBit then "Final scanned bit" else "Answer"
    IO.println s!"{label}  {y}"

def packetLimit (limit : Nat) : IO Unit := do
  IO.println s!"Packet limit reached after {limit} operations. At least one more is defined."

def showPackets (r : Reduce.Report) (poly : Bool) : IO Unit := do
  IO.println s!"Halt after {r.packets} packet operations and cleanup"
  IO.println s!"Target D0 events  {r.events}"
  IO.println s!"Target final gap  {r.gap}"
  let label := if poly then "Final scanned bit" else "Answer"
  IO.println s!"{label}  {r.output}"
  if let some n := r.moves then IO.println s!"Target head moves  {n}"

def measureReduced (s : Source) (mode : Mode) (dense : Bool) (limit : Nat) (moves : Bool) : IO Unit := do
  let v := match dense,mode with
    | false,.numerical => Reduce.Numeric.packets s.machine s.config limit moves
    | false,.decision => Reduce.Decision.packets s.machine s.config limit moves
    | false,.solo => Solo.packets s.machine s.config limit moves
    | true,.numerical => Dense.Numeric.packets s.machine s.config limit moves
    | true,.decision => (Dense.poly s.machine).packets s.config limit moves
    | true,.solo => (Dense.solo s.machine).packets s.config limit moves
  match v with
  | none => packetLimit limit
  | some report => showPackets report mode.returnsBit

def reduced (s : Source) (mode : Mode) (args : List String) (dense := false) : IO Unit := do
  match args with
  | ["--packets", limit] => measureReduced s mode dense (← readNat limit) false
  | ["--packets", limit, "--moves"] => measureReduced s mode dense (← readNat limit) true
  | _ =>
    let a := match dense,mode with
      | false,.numerical => numerical s
      | false,.decision => decision s
      | false,.solo => solo s
      | true,.numerical => denseNumeric s
      | true,.decision => denseDecision (Dense.poly s.machine) s.config
      | true,.solo => denseDecision (Dense.solo s.machine) s.config
    match args with
    | [] => showReduced a
    | ["--export", path] => showReduced a; writeTape a.cells a.make path 1024
    | ["--export", path, size] => showReduced a; writeTape a.cells a.make path (← readNat size)
    | ["--run", limit] => runReduced s a mode (← readNat limit)
    | _ => throw (IO.userError
      "Use --run LIMIT, --packets LIMIT [--moves] or --export FILE [MAX_MiB].")

def showPoly (s : Source) : IO Unit := do
  let m := Poly.size s.config
  IO.println s!"{m} stack records, {Poly.capacity m} clock cells"
  IO.println s!"{Poly.labels s.n} packet labels, {256*2^Poly.exponent s.n} commands per period"
  IO.println s!"{Poly.length s.n m} cells including the trailing blank"

def showReport (r : Poly.Report) : IO Unit :=
  showPackets ⟨r.packets,r.gap,r.events,r.bit.toNat,r.moves⟩ true

def runPackets (s : Source) (limit : Nat) (moves : Bool) : IO Unit := do
  match Poly.packets s.machine s.config limit moves with
  | some r => showReport r
  | none => packetLimit limit

def runPoly (s : Source) (limit : Nat) : IO Unit := do
  match Poly.run s.machine s.config limit with
  | .running n =>
    IO.println s!"Still running after {simulated limit}."
    IO.println s!"Next source checkpoint at D0 event {n}"
  | .halts t r =>
    IO.println s!"Source stopped after {simulated t}"
    showReport r

def snapshot {n : Nat} (d : Binary.Config (Fin n)) : String :=
  let bits (xs : List Bool) := String.ofList (xs.map fun b => if b then '1' else '0')
  let state := Char.ofNat ('A'.toNat+d.state.val)
  let tape := bits d.tape.left.reverse ++ "@" ++ bits (d.tape.read :: d.tape.right)
  s!"{state}  {tape}"

def recordOutput (s : Source) (limit : Nat) : IO Unit := do
  match Poly.record s.machine s.config limit with
  | none => IO.println s!"Still running after {simulated limit}."
  | some d =>
    IO.println s!"Final source  {snapshot d}"
    IO.println s!"Answer  {Result.answer d}"

def showPoint (s : Source) (t : Nat) (packets : Bool) : IO Unit := do
  let v := if packets then Poly.inspect s.machine s.config t else Poly.predict s.machine s.config t
  let some (k,d,_) := v | do
    IO.println s!"No checkpoint at step {t}. The source halted earlier."
    return
  IO.println s!"Source step {t}  {snapshot d}"
  IO.println s!"Packet operations  {k}"
  IO.println s!"Target D0 events  {k * Poly.period s.machine}"

def checkPoly : IO Unit := do
  let s ← parseSource "1RA---" "1@01"
  let .running n := Poly.run s.machine s.config 0 | throw (IO.userError "Unexpected early halt.")
  let .halts 1 r := Poly.run s.machine s.config 1 | throw (IO.userError "Expected a one-step run.")
  let some timed := Poly.packets s.machine s.config 1124 true |
    throw (IO.userError "Expected the packet queue to be empty.")
  unless r == { timed with moves := none } && r.bit && r.packets == 1124 &&
      timed.moves == some 3914685888831753698921963995 && n == 896 * 2^35 &&
      r.gap == 23549976772611 && r.events == 38636049399809 do
    throw (IO.userError "Unexpected polynomial-time measurements.")
  unless (Poly.packets s.machine s.config 1123 false).isNone do
    throw (IO.userError "The packet limit was ignored.")
  let some (k,d,_) := Poly.inspect s.machine s.config 1 | throw (IO.userError "Missing checkpoint.")
  unless k == 896 && d.tape.left == [true,true] && d.tape.read && d.tape.right.isEmpty &&
      (Poly.inspect s.machine s.config 2).isNone do throw (IO.userError "Incorrect snapshot.")
  let pre ← parseSource "0LB1LB_1LC1LC_0RD1RD_------" "011"
  let some out := Poly.record pre.machine pre.config 3 | throw (IO.userError "Missing final snapshot.")
  unless snapshot out == "D  0@1011" && Result.answer out == 13 &&
      (Poly.record pre.machine pre.config 2).isNone do throw (IO.userError "Incorrect recording.")
  let sweep ← parseSource "1RA1RA" "0"
  for i in [0,1,2,7,17] do
    let a := Poly.inspect sweep.machine sweep.config i
    unless a.isSome && a == Poly.predict sweep.machine sweep.config i do
      throw (IO.userError s!"Sweep checkpoint mismatch at step {i}.")
  IO.println "Checkpoints, source and packet clocks, final bit and individual head moves verified"

def checkReduced : IO Unit := do
  let s ← parseSource "---1LA" "1"
  let u := numerical s
  let v := decision s
  unless u.before == 467 && u.after == 216 && (u.cells+7)/8 == 60227585 &&
      v.before == 35042 && v.after == 1545 && (v.cells+7)/8 == 922746881 do
    throw (IO.userError "Unexpected reduction of the packet alphabet.")
  let .halts 1 g e 2 := Reduce.Numeric.run s.machine s.config 1 |
    throw (IO.userError "Expected the numerical compiler to return two.")
  let .halts 1 h f 0 := Reduce.Decision.run s.machine s.config 1 |
    throw (IO.userError "Expected a zero under the final head.")
  unless g == 64643923973 && e == 106062675969 && h == 188278112259 && f == 308654637057 do
    throw (IO.userError "Incorrect measurements for the reduced files.")
  let some x := Reduce.Numeric.packets s.machine s.config 1580 true |
    throw (IO.userError "Incomplete numerical run.")
  let some y := Reduce.Decision.packets s.machine s.config 287 true |
    throw (IO.userError "Incomplete decision run.")
  unless x == ⟨1580,g,e,2,some 29650704971839334419805⟩ &&
      y == ⟨287,h,f,0,some 251489336295753533628875⟩ do
    throw (IO.userError "Unexpected reduced packet computation.")
  IO.println "Both reduced alphabets, file sizes, output conventions and halt times verified"

def checkSolo : IO Unit := do
  let s ← parseSource "---1LA" "1"
  let a := solo s
  unless a.before == 5203 && a.after == 491 && a.cells == 677380101 do
    throw (IO.userError "Unexpected single-record layout.")
  let .halts 1 g e 0 := Solo.run s.machine s.config 1 |
    throw (IO.userError "Expected one step returning zero.")
  let some x := Solo.packets s.machine s.config 101 true |
    throw (IO.userError "Expected the packet queue to be empty.")
  unless g == 8322023427 && e == 13617332225 && x == ⟨101,g,e,0,some 495400612768543949723⟩ do
    throw (IO.userError "Incorrect single-record measurements.")
  IO.println "Four-pass scans, reduced program, final bit and head moves verified"

def checkDense : IO Unit := do
  let s ← parseSource "---1LA" "1"
  let a := denseNumeric s
  let b := denseDecision (Dense.poly s.machine) s.config
  let d := denseDecision (Dense.solo s.machine) s.config
  unless a.cells == 15056903 && b.cells == 115343365 && d.cells == 21168133 do
    throw (IO.userError "Unexpected dense file sizes.")
  let some x := Dense.Numeric.packets s.machine s.config 1580 true |
    throw (IO.userError "Incomplete dense numerical run.")
  let some y := (Dense.poly s.machine).packets s.config 287 true |
    throw (IO.userError "Incomplete dense parity run.")
  let some z := (Dense.solo s.machine).packets s.config 101 true |
    throw (IO.userError "Incomplete dense four-pass run.")
  unless x == ⟨1580,2020122629,3314458625,2,some 28955789104514013841⟩ &&
      y == ⟨287,2941845507,4822728705,0,some 61399042613804583715⟩ &&
      z == ⟨101,260063235,425541633,0,some 483794303789559479⟩ do
    throw (IO.userError "Unexpected dense measurements.")
  IO.println "Dense programs, both output conventions and all three halt times verified"

def check : IO Unit := do
  checkMasks
  let seek := (← parseSource "---1RA" "1").input
  let stop := (← parseSource "------" "1").input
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
  let prepend := (← parseSource "0LB1LB_1LC1LC_0RD1RD_------" "011").input
  unless prepend.program == 2^99 && prepend.size == 8 && prepend.total == prepend.phase+1 do
    throw (IO.userError "Unexpected layout for twice plus one.")
  let both := (← parseSource "---1RA" "11@001").input
  unless both.size == 8 && both.total == both.phase+1 do
    throw (IO.userError "Source head position mismatch.")
  IO.println "Full tape windows, source-rule change and source head position verified"
  checkFixed
  checkRuns
  checkCompact
  checkPoly
  checkReduced
  checkSolo
  checkDense

def usage := "lake exe tape14 TABLE TAPE [OFFSET[:COUNT] ...]\n\
  lake exe tape14 --compact TABLE TAPE [--export FILE [MAX_MiB]]\n\
  lake exe tape14 --poly TABLE TAPE [--run LIMIT | --packets LIMIT [--moves]]\n\
  lake exe tape14 --poly TABLE TAPE [--at STEP | --observe STEP | --record LIMIT]\n\
  lake exe tape14 --compact TABLE TAPE (--reduce | --dense) [--run LIMIT | --packets LIMIT [--moves] | --export FILE [MAX_MiB]]\n\
  lake exe tape14 --poly TABLE TAPE (--reduce | --dense) [--run LIMIT | --packets LIMIT [--moves] | --export FILE [MAX_MiB]]\n\
  lake exe tape14 --solo TABLE TAPE [--dense] [--run LIMIT | --packets LIMIT [--moves] | --export FILE [MAX_MiB]]\n\
  lake exe tape14 --fixed COPIES [OFFSET[:COUNT] ...]\n\
  lake exe tape14 --wrap WORD [OFFSET[:COUNT] ...]\n\
  lake exe tape14 --from-events COUNT\n\
  lake exe tape14 --unwrap GAP\n\
  Example  lake exe tape14 ---1RA 1 start:16 delimiter-8:12 header:16 end-8:12\n\
  Each source row gives the actions on 0 and 1. Separate rows with _.\n\
  Use --- to halt. Start in A at @ or at the first bit when @ is absent.\n\
  An address can be an integer or a printed name with a signed offset.\n\
  Replace the windows with --run LIMIT for a bounded simulation in source steps.\n\
  On a fixed tape these steps include the preamble.\n\
  --from-events converts a final D0 count to the gap for --fixed and --wrap.\n\
  --fixed reads the fixed universal tape. --wrap encodes a fourteen-state input.\n\
  --unwrap recovers the inner run length from the final gap of a --wrap input.\n\
  --compact measures the smaller tape. Use --run LIMIT to simulate the source.\n\
  Use --moves LIMIT in place of --run LIMIT to also count individual head moves on halt.\n\
  --export writes a new file, up to 1024 MiB by default. --read-compact GAP decodes the answer.\n\
  --reduce removes unreachable labels and merges equivalent packet instructions.\n\
  --dense uses alphabet reduction and stores the lookup table in bit planes.\n\
  --solo uses one packet per record and returns the final scanned bit.\n\
  --poly uses the polynomial-time compiler and returns the final scanned bit.\n\
  --at predicts a source checkpoint. --observe reads it by executing the packet queue.\n\
  --record retains the full source configuration at halt, with a limit in source steps.\n\
  --packets limits packet operations. An optional --moves also measures the original physical table.\n\
  Use lake exe tape14 --check to run the finite cross-checks."

end Tape14

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--check"] => Tape14.check
    | ["--help"] => IO.println Tape14.usage
    | "--poly" :: table :: tape :: "--dense" :: rest =>
      Tape14.reduced (← Tape14.parseSource table tape) .decision rest true
    | "--compact" :: table :: tape :: "--dense" :: rest =>
      Tape14.reduced (← Tape14.parseSource table tape) .numerical rest true
    | "--solo" :: table :: tape :: "--dense" :: rest =>
      Tape14.reduced (← Tape14.parseSource table tape) .solo rest true
    | "--poly" :: table :: tape :: "--reduce" :: rest =>
      Tape14.reduced (← Tape14.parseSource table tape) .decision rest
    | "--compact" :: table :: tape :: "--reduce" :: rest =>
      Tape14.reduced (← Tape14.parseSource table tape) .numerical rest
    | "--solo" :: table :: tape :: rest =>
      Tape14.reduced (← Tape14.parseSource table tape) .solo rest
    | "--solo" :: _ =>
      throw (IO.userError "Use --solo TABLE TAPE with --run LIMIT, --packets LIMIT [--moves] or --export FILE [MAX_MiB].")
    | ["--poly", table, tape] =>
      Tape14.showPoly (← Tape14.parseSource table tape)
    | ["--poly", table, tape, "--at", t] =>
      Tape14.showPoint (← Tape14.parseSource table tape) (← Tape14.readNat t) false
    | ["--poly", table, tape, "--observe", t] =>
      Tape14.showPoint (← Tape14.parseSource table tape) (← Tape14.readNat t) true
    | ["--poly", table, tape, "--record", limit] =>
      Tape14.recordOutput (← Tape14.parseSource table tape) (← Tape14.readNat limit)
    | ["--poly", table, tape, "--run", limit] =>
      Tape14.runPoly (← Tape14.parseSource table tape) (← Tape14.readNat limit)
    | ["--poly", table, tape, "--packets", limit] =>
      Tape14.runPackets (← Tape14.parseSource table tape) (← Tape14.readNat limit) false
    | ["--poly", table, tape, "--packets", limit, "--moves"] =>
      Tape14.runPackets (← Tape14.parseSource table tape) (← Tape14.readNat limit) true
    | "--poly" :: _ =>
      throw (IO.userError "Use --poly TABLE TAPE with --at STEP, --observe STEP, --record LIMIT, --run LIMIT or --packets LIMIT [--moves].")
    | ["--read-compact", gap] => IO.println (Compact.readGap (← Tape14.readNat gap))
    | ["--compact", table, tape, "--run", limit] =>
      Tape14.runCompact (← Tape14.parseSource table tape) (← Tape14.readNat limit) false
    | ["--compact", table, tape, "--moves", limit] =>
      Tape14.runCompact (← Tape14.parseSource table tape) (← Tape14.readNat limit) true
    | ["--compact", table, tape] =>
      Tape14.showCompact (← Tape14.parseSource table tape)
    | ["--compact", table, tape, "--export", path] =>
      Tape14.exportCompact (← Tape14.parseSource table tape) path 1024
    | ["--compact", table, tape, "--export", path, size] =>
      Tape14.exportCompact (← Tape14.parseSource table tape) path (← Tape14.readNat size)
    | "--compact" :: _ =>
      throw (IO.userError "Use --compact TABLE TAPE with --run LIMIT, --moves LIMIT or --export FILE [MAX_MiB].")
    | ["--fixed", count, "--run", limit] =>
      Tape14.runFixed (← Tape14.readNat count) (← Tape14.readNat limit) false
    | ["--wrap", word, "--run", limit] =>
      Tape14.runFixed (← Tape14.wrap word) (← Tape14.readNat limit) true
    | ["--from-events", count] => IO.println (Observe.fromD (← Tape14.readNat count))
    | "--fixed" :: count :: queries => Tape14.showFixed (← Tape14.readNat count) queries
    | "--wrap" :: word :: queries => Tape14.showFixed (← Tape14.wrap word) queries
    | ["--unwrap",gap] => IO.println (Fixed.read (← Tape14.readNat gap))
    | [table, tape, "--run", limit] =>
      Tape14.runSource (← Tape14.parseSource table tape) (← Tape14.readNat limit)
    | table :: tape :: queries =>
      Tape14.display (← Tape14.parseSource table tape).input queries
    | _ =>
      IO.eprintln Tape14.usage
      return 2
    return 0
  catch e =>
    IO.eprintln e
    return 1

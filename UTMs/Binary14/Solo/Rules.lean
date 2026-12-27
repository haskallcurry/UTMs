module

public import UTMs.Binary14.Solo.Controller

/-!
# Four shifts of the header and record packets

A forward wrap in the first pass puts a temporary packet immediately
before the record. The third pass uses the reflected position to
delete this packet. The last pass restores zero and can prepend a record.
-/

@[expose] public section

namespace UTMs.Binary14.Solo.Controller

open List Slot
open Counter (Shift)

variable {σ α : Type} (P : Controller σ α)

def prefixMove (stop : Option Bool) (push : ℕ → Option α) (i : Fin 4) : Header → Shift
  | .start => match stop with
    | none => .same
    | some b => if i.val = 0 ∧ b then .same else .down
  | .wait => .same
  | .trim p => if i.val < 3-p.val then .up else .same
  | .reset p => match push p.val with
    | none => if i.val < 3-p.val then .down else .same
    | some _ => if 3-p.val ≤ i.val then .up else .same

def prefixWrite (s : σ) (stop : Option Bool) (next : ℕ → σ) (push : ℕ → Option α)
    (i : Fin 4) : Header → ℕ → ℕ → Slot σ α
  | .start => fun _ _ => if stop.isSome then drain else header s i .wait
  | .wait => fun q _ => header s i (.trim (residue q))
  | .trim p => fun _ _ => header s i (.reset p)
  | .reset p =>
    let v := next p.val
    match push p.val with
    | none => fun _ _ => header v i .start
    | some x => fun _ t => if t = 0 then header v i .start else body v x .start

def move : Slot σ α → Shift
  | .drain | .drop => .down
  | .pad => .same
  | .header s i k => prefixMove (P.stop s) (P.push s) i k
  | .body s x .start =>
    if (P.stop s).isSome then .down else if P.signal s x then .up else .same
  | .body _ _ (.trim u) => if u then .down else .same
  | .body _ _ _ => .same

def write : Slot σ α → ℕ → ℕ → Slot σ α
  | .pad, _, _ => .drop
  | .drain, _, _ | .drop, _, _ => .drain
  | .header s i k, q, t => prefixWrite s (P.stop s) (P.next s) (P.push s) i k q t
  | .body s x .start, q, t =>
    if (P.stop s).isSome then drain
    else if P.signal s x ∧ q = 3 ∧ t = 0 then pad
    else body s x (.wait (residue q) (P.signal s x && q != 3))
  | .body s x (.wait b u), q, _ => body (P.next s q) (P.edit s x b.val q) (.trim u)
  | .body s x (.trim _), _, _ => body s x .reset
  | .body s x .reset, _, _ => body s x .start

def rules [DecidableEq σ] [DecidableEq α] : Compact.Rules (Slot σ α) :=
  let names := P.names
  let a := names.toArray
  { size := names.length
    label := fun i => a[i]?
    number := fun z => let i := P.address z; if a[i]? = some z then i else names.idxOf z
    bound := P.bound
    recover := P.recover
    move := P.move
    write := P.write }

end UTMs.Binary14.Solo.Controller

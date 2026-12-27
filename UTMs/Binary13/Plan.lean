module

public import UTMs.Binary13.Across

/-!
# A finite control for rows with one insertion point

The two ends of a record carry the same letter. A signal opens a
displacement at the left end and closes it at the right. After the
intervening train grows, both ends can recover the parity on entry.
-/

@[expose] public section

namespace UTMs.Binary13

inductive Job (α : Type)
  | add (left : Bool)
  | seal (x : α)
  deriving Fintype

inductive Order (σ α : Type)
  | scan
  | make (job : Job α) (next : σ)
  | halt

structure Plan (σ α : Type) where
  order : σ → Order σ α
  signal : σ → α → Bool
  edit : σ → α → Bool → Bool → α
  next : σ → Bool → σ

namespace Plan

inductive Pulse (σ α : Type)
  | boost
  | make (job : Job α) (next : σ)
  | stop
  deriving Fintype

inductive Phase (σ α : Type)
  | start (s : σ)
  | link (s : σ)
  | sense (s : σ)
  | update (s : σ) (prior : Bool)
  | fix (s : σ)
  | settle (s : σ)
  | ignite (job : Job α) (next : σ)
  | produce (job : Job α) (next : σ)
  | fill (job : Job α) (next : σ)
  | done
  deriving Fintype

inductive Role (α : Type)
  | head | corner | gate | endcap | tail
  | left (x : α) | right (x : α)
  deriving Fintype

inductive Label (σ α : Type)
  | mark (p : Phase σ α) (l : Role α)
  | temp (left : Bool)
  deriving Fintype

abbrev Tile (σ α : Type) := Cell (Label σ α) (Pulse σ α)
abbrev Line (σ α : Type) := List (Tile σ α)
abbrev Wire (σ α : Type) := Option (Pulse σ α)
abbrev Spot (σ α : Type) := Face (Label σ α)

variable {σ α : Type} (P : Plan σ α)

def mark (p : Phase σ α) (l : Role α) : Spot σ α := .letter (.mark p l)
def temp (a : Bool) : Spot σ α := .letter (.temp a)
def put (p : Phase σ α) (l : Role α) : Tile σ α := plain (mark p l)
def beginAt (e : Wire σ α) (p : Phase σ α) (l : Role α) : Tile σ α :=
  .normal (mark p l) none e
def endAt (e : Wire σ α) (p : Phase σ α) (l : Role α) : Tile σ α :=
  .normal (mark p l) e none

def pulse (b : Bool) : Wire σ α := if b then some .boost else none

def arm (s : σ) (l : Role α) : Tile σ α :=
  match l with
  | .left x => beginAt (pulse (P.signal s x)) (.link s) l
  | .right x => endAt (pulse (P.signal s x)) (.link s) l
  | _ => put (.link s) l

def prior (s : σ) (l : Role α) (b : Bool) : Bool :=
  match l with
  | .left _ => b
  | .right x => b ^^ P.signal s x
  | _ => false

def renew (s : σ) (q b : Bool) (l : Role α) : Tile σ α :=
  let p := Phase.fix (α := α) (P.next s b)
  match l with
  | .head => beginAt (pulse b) p l
  | .corner => endAt (pulse b) p l
  | .left x => put p (.left (P.edit s x q b))
  | .right x => put p (.right (P.edit s x q b))
  | _ => put p l

def openGate (p : Phase σ α) (e : Wire σ α) (l : Role α) : Tile σ α :=
  match l with
  | .gate => beginAt e p l
  | .endcap => endAt e p l
  | _ => put p l

def closeGate (j : Job α) (s : σ) (l : Role α) : Tile σ α :=
  match l,j with
  | .endcap,.seal x => put (.start s) (.right x)
  | _,_ => put (.start s) l

def finish (l : Role α) : Tile σ α :=
  match l with
  | .head => beginAt (some .stop) .done l
  | .tail => endAt (some .stop) .done l
  | _ => put .done l

def control (p : Phase σ α) (l : Role α) (b : Bool) : Tile σ α :=
  match p with
  | .start s =>
    match P.order s with
    | .scan => P.arm s l
    | .make j s' => openGate (.ignite j s') (some .boost) l
    | .halt => finish l
  | .link s => put (.sense s) l
  | .sense s => put (.update s (P.prior s l b)) l
  | .update s q => P.renew s q b l
  | .fix s => put (.settle s) l
  | .settle s => put (.start s) l
  | .ignite j s => put (.produce j s) l
  | .produce j s => openGate (.fill j s) (some (.make j s)) l
  | .fill j s => closeGate j s l
  | .done => .drain

def rule : Rule (Label σ α) (Pulse σ α)
  | .letter (.mark p l), b, _ => P.control p l b
  | .blank, _, some .boost => .grow
  | .pad, _, some (.make (.add a) _) => plain (temp a)
  | .pad, _, some (.make (.seal _) s) => put (.start s) .endcap
  | .letter (.temp a), _, some (.make (.seal x) s) =>
    if a then put (.start s) (.left x) else plain .blank
  | _, _, some .stop => .drain
  | x, _, _ => plain x

abbrev Hardware := Device P.rule

end Plan

end UTMs.Binary13

module

public import UTMs.Binary13.Broadcast
public import UTMs.Binary13.Insert
public import UTMs.Binary13.Shutdown

/-!
# Logical records with one optional push

The finite control is independent of the train size. An extra
sequence of ordinary records supplies a timer for insertion.
During a data scan the timer is inert. During a timer scan it
performs the same inclusive prefix XOR as the physical program.
-/

@[expose] public section

namespace UTMs.Binary13

open List Binary14

structure Controller (σ α : Type) where
  stop : σ → Bool
  signal : σ → α → Bool
  edit : σ → α → Bool → Bool → α
  next : σ → Bool → σ
  push : σ → Bool → Option α

namespace Controller

inductive State (σ α : Type)
  | run (s : σ)
  | count (s : σ) (x : α)
  | emit (s : σ) (x : α) (left : Bool)
  | close (s : σ) (x : α)
  | wait (s : σ)
  deriving Fintype

abbrev Item (α : Type) := α ⊕ Bool

variable {σ α : Type} (C : Controller σ α)

def applyEdit (s : σ) (p : Bool) (x : α × Bool) := C.edit s x.1 x.2 p

def step (s : σ) (xs : List α) :=
  let v := Parity.scan (C.signal s) false xs
  (C.next s v.1,(C.push s v.1).toList ++ v.2.map (C.applyEdit s v.1))

def order : State σ α → Order (State σ α) (Item α)
  | .run s => if C.stop s then .halt else .scan
  | .count .. | .wait .. => .scan
  | .emit s x b => .make (.add b) (if b then .close s x else .count s x)
  | .close s x => .make (.seal (.inl x)) (.wait s)

def timerBit : Item α → Bool
  | .inl _ => false
  | .inr b => b

def dataBit (s : σ) : Item α → Bool
  | .inl x => C.signal s x
  | .inr _ => false

def timerEdit (x : Item α) (q : Bool) : Item α :=
  match x with
  | .inl a => .inl a
  | .inr b => .inr (q ^^ b)

def dataEdit (s : σ) (x : Item α) (q p : Bool) : Item α :=
  match x with
  | .inl a => .inl (C.edit s a q p)
  | .inr b => .inr b

def advance (s : σ) (p : Bool) :=
  match C.push s p with
  | none => State.run (C.next s p)
  | some x => .count (C.next s p) x

def follow : State σ α → Bool → State σ α
  | .run s, p => C.advance s p
  | .count s x, p => .emit s x p
  | .wait s, p => if p then .run s else .wait s
  | t, _ => t

def plan : Plan (State σ α) (Item α) where
  order := C.order
  signal := fun
    | .run s => C.dataBit s
    | _ => timerBit
  edit := fun
    | .run s => C.dataEdit s
    | _ => fun x q _ => timerEdit x q
  next := C.follow

abbrev Hardware := C.plan.Hardware

def data (xs : List α) (bits : List Bool) : List (Item α) := xs.map .inl ++ bits.map .inr

theorem data_scan (s : σ) (xs : List α) (bits : List Bool) (b : Bool) :
    let v := Parity.scan (C.signal s) b xs
    let u := Parity.scan (C.plan.signal (.run s)) b (data xs bits)
    u.1 = v.1 ∧ u.2.map (C.plan.result (.run s) v.1) = data (v.2.map (C.applyEdit s v.1)) bits := by
  induction xs generalizing b with
  | nil =>
    induction bits with
    | nil => exact ⟨rfl,rfl⟩
    | cons t bits ih =>
      change (Parity.scan (C.dataBit s) b (Sum.inr t::data [] bits)).1 = b ∧
        (Parity.scan (C.dataBit s) b (Sum.inr t::data [] bits)).2.map
          (C.plan.result (.run s) b) = Sum.inr t :: data [] bits
      rw [Parity.scan, dataBit,Bool.xor_false,map_cons]
      exact ⟨ih.1,congrArg (Sum.inr t :: ·) ih.2⟩
  | cons x xs ih =>
    have h := ih (b ^^ C.signal s x)
    simp only [data,map_cons,cons_append,Parity.scan,plan,dataBit] at h ⊢
    exact ⟨h.1,congrArg (Sum.inl (C.edit s x b (Parity.scan (C.signal s)
      (b ^^ C.signal s x) xs).1) :: ·) h.2⟩

theorem run_data (D : C.Hardware) (s : σ) (xs : List α) (bits : List Bool)
    (ho : C.stop s = false) :
    let v := Parity.scan (C.signal s) false xs
    Plan.Runs D (.run s) [] (data xs bits) (C.advance s v.1) []
      (data (v.2.map (C.applyEdit s v.1)) bits) := by
  have ha := Plan.scan D (.run s) [] (data xs bits) (by simp [plan,order,ho])
  have hh := C.data_scan s xs bits false
  dsimp only at ha hh
  rw [hh.1,hh.2] at ha
  exact ha

end Controller

end UTMs.Binary13

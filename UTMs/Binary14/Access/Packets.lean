module

public import UTMs.Binary14.Access.Even
public import UTMs.Binary14.Access.View

/-!
# Indexing the queue payload

Represent both binary stacks by their values, even when the unary
expansion of those values would be too large to construct.
-/

@[expose] public section

namespace UTMs.Binary14.Access

open List Words Result Counter View

variable {Q : Type}

def middle (c : Binary.Config Q) : View (Binary.Letter Q) :=
  let f := Binary.Letter.broadcast c.state
  one (f .header) ++ fill (Binary.number c.tape.left) (f .L) ++
    fill (Binary.number c.tape.right) (f .R) ++ one (f .trailer)

def letters (c : Binary.Config Q) :=
  let m := middle c
  m ++ fill (2^Nat.clog 2 m.size - m.size) Binary.Letter.dummy

def smallBlock (x : Binary.Letter Q) :=
  (⟨18,id⟩ : View ℕ).map (Result.small (Result.entry x) false)

def packets (c : Binary.Config Q) := (letters c).expand 18 smallBlock

theorem middle_exact (c : Binary.Config Q) :
    (middle c).Represents (Binary.middle c) :=
  (((single _).append (filled _ _)).append (filled _ _)).append (single _)

theorem letters_exact (c : Binary.Config Q) :
    (letters c).Represents (Binary.middle c ++
      replicate (2 ^ Nat.clog 2 (Binary.middle c).length - (Binary.middle c).length)
        Binary.Letter.dummy) := by
  rw [(middle_exact c).length]
  exact (middle_exact c).append (filled _ _)

theorem initial_size (c : Binary.Config Q) : (initial c).length = (letters c).size := by
  rw [← Result.length_letters, initial_letters]
  exact (letters_exact c).length

theorem small_exact (x : Binary.Letter Q) :
    (smallBlock x).Represents (Result.block false (entry x)) :=
  (nums 18).map _

theorem packets_exact (c : Binary.Config Q) :
    (packets c).Represents (row (initial c)) := by
  rw [initial, row, flatMap_map]
  exact (letters_exact c).expand small_exact (fun _ => rfl)

def Shape.period (L : Shape) := 144*(16*L.g)
def Shape.unitSize (L : Shape) := 8*(16*L.g)
def Shape.after (L : Shape) := L.period-L.before-16*(2*L.r+33)

def address (r v : ℕ) (b : Bool) := fill v b ++ fill (r-v) (!b)

def code (r v : ℕ) (s : Shift) :=
  address r v false ++ literal (middleCode s) ++ address r v true

def spaced (b : Bool) := one b ++ fill 15 false

def packet (L : Shape) (v : ℕ) (s : Shift) :=
  fill L.before false ++ (code L.r v s).expand 16 spaced ++ fill L.after false

def encodedBit (n : ℕ) (b : Bool) : View Bool :=
  ⟨n+n, fun i => i%2 == 1 || !b⟩

theorem encodedBit_exact (n : ℕ) (b : Bool) :
    (encodedBit n b).Represents (Words.block n b) := by
  have he : encodedBit n b = (fill n b).expand 2 (fun t => literal (Words.pair t)) := by
    unfold encodedBit View.expand
    congr 1
    · simp [fill, Nat.two_mul]
    · funext i
      have h : i%2 = 0 ∨ i%2 = 1 := by omega
      rcases h with hi|hi <;> rw [hi] <;> rfl
  rw [he, Words.block, copies]
  have hu := (filled n b).expand (n := 2)
    (fun t => exact_literal (Words.pair t)) (fun _ => rfl)
  simpa [flatMap_def] using hu

variable {α : Type} [DecidableEq α] (T : Table α)

theorem address_exact (x : α) (b : Bool) :
    (address T.r (T.number x) b).Represents (T.address x b) :=
  (filled _ _).append (filled _ _)

theorem code_exact (x : α) :
    (code T.r (T.number x) (T.move x)).Represents (T.code x) :=
  ((address_exact T x false).append (exact_literal _)).append (address_exact T x true)

theorem packet_exact (x : α) :
    (packet (shape T) (T.number x) (T.move x)).Represents (T.packet x) := by
  have hs (b : Bool) : (spaced b).Represents (b :: replicate 15 false) :=
    (single b).append (filled 15 false)
  exact ((filled T.before false).append
    ((code_exact T x).expand hs (n := 16) (fun _ => rfl))).append (filled T.afterSize false)

def dataView (L : Shape) (idx : α → ℕ) (move : α → Shift) (v : View α) :=
  let words := v.expand L.period fun x => packet L (idx x) (move x)
  words.expand L.H (encodedBit L.n)

def payload (L : Shape) (idx : α → ℕ) (move : α → Shift) (v : View α) (q : ℕ) :=
  dataView L idx move v ++
    (fill (q*L.unitSize) false).expand L.H (encodedBit L.n)

theorem data_exact {xs : List α} {v : View α} (hv : v.Represents xs) :
    (dataView (shape T) T.number T.move v).Represents
      (data (half T.costExp) (xs.flatMap T.packet)) := by
  have hu := hv.expand (n := T.period) (packet_exact T) (fun x =>
    (packet_exact T x).length.symm.trans (T.packet_ok x).1)
  exact hu.expand (n := (shape T).H) (encodedBit_exact (half T.costExp)) (fun _ => rfl)

theorem payload_exact {xs : List α} {v : View α} (hv : v.Represents xs) (q : ℕ) :
    (payload (shape T) T.number T.move v q).Represents (Encoding.payload T ⟨q,xs⟩) := by
  rw [Encoding.payload, data_append]
  exact (data_exact T hv).append ((filled (q*T.unitSize) false).expand (n := (shape T).H)
    (encodedBit_exact (half T.costExp)) (fun _ => rfl))

end UTMs.Binary14.Access

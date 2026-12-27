module

public import UTMs.Binary14.Access.Odd

/-!
# Compressing the program into a list of nonempty sites

Blank rows contribute to a single rectangle computed once per query.
The remaining positions are described by their length and, for the
seventeen fixed words, an index into the lookup table.
-/

@[expose] public section

namespace UTMs.Binary14.Access

open List Words Counter

def errorBit (n x y : ℕ) (p : Bool) (a : ℕ) (ws : Program) :=
  programBit n x y p a ws ^^ base n x y p a (price ws)

variable {a k z x y : ℕ} {p : Bool}

theorem bit_append (n x y : ℕ) (p : Bool) (a : ℕ) (u v : Program) :
    programBit n x y p a (u++v) =
      (programBit n x y p a u ^^ programBit n x y p (a + price u) v) := by
  induction u generalizing a with
  | nil => simp [programBit]
  | cons w u ih =>
    rw [cons_append, programBit, ih, programBit, price_cons, Nat.add_assoc, Bool.xor_assoc]

theorem error_append (n x y : ℕ) (p : Bool) (a : ℕ) (u v : Program) :
    errorBit n x y p a (u++v) =
      (errorBit n x y p a u ^^ errorBit n x y p (a + price u) v) := by
  simp only [errorBit, base, bit_append, price_append, parity.add,
    Nat.add_assoc]
  have he (r s t v w : Bool) :
      ((r ^^ s) ^^ (t && (v ^^ w))) = ((r ^^ (t && v)) ^^ (s ^^ (t && w))) := by
    cases t <;> simp [Bool.xor_left_comm, Bool.xor_comm]
  exact he _ _ _ _ _

theorem error_cons (n x y : ℕ) (p : Bool) (a : ℕ) (w : Word) (ws : Program) :
    errorBit n x y p a (w::ws) =
      (change n x y p a w ^^ errorBit n x y p (a + (w.length+1)) ws) := by
  simpa [change, errorBit, programBit] using error_append n x y p a [w] ws

theorem error_nil (n x y : ℕ) (p : Bool) (a : ℕ) :
    errorBit n x y p a [] = false := by simp [errorBit, programBit, base]

theorem error_pad (hy : y < 2^k) (x : ℕ) (p : Bool) (a m : ℕ) :
    errorBit (2^k) x y p a (pad m) = false := by
  induction m generalizing a with
  | zero => exact error_nil _ _ _ _ _
  | succ m ih =>
    rw [pad, replicate_succ, ← pad, error_cons, ih]
    simp [change, siteBit, base, parity, parity.full hy, Bool.and_comm, Bool.and_left_comm,
      Bool.and_assoc]

theorem sparse_cons (hy : y < 2^k) (x : ℕ) (p : Bool) (a : ℕ) (w : Word) (ws : Program) :
    errorBit (2^k) x y p a (sparse (w::ws)) =
      (change (2^k) x y p a w ^^ errorBit (2^k) x y p (a+w.length+16) (sparse ws)) := by
  rw [sparse, flatMap_cons, cons_append, ← sparse, error_cons, error_append, error_pad hy,
    Bool.false_xor, show price (pad 15) = 15 by rfl]
  rw [show a+(w.length+1)+15 = a+w.length+16 by omega]

/-- Compact representation of the word at a site. -/
inductive Piece
  | zeros (m : ℕ)
  | wave (j : ℕ)
  deriving Repr, Inhabited

def Piece.size (g : ℕ) : Piece → ℕ
  | .zeros m => m
  | .wave j => width j * g * weight j

def plan (r J : ℕ) : List Piece :=
  let addr := replicate r (.zeros (16*J) : Piece)
  addr ++ (range 17).flatMap (fun j =>
    .wave j :: if j < 16 then [.zeros (16*(r*J))] else []) ++ addr

variable {α : Type} [DecidableEq α] (T : Table α)

def Piece.word : Piece → Word
  | .zeros m => replicate m false
  | .wave j => T.waveInst j

theorem Piece.length (s : Piece) : (s.word T).length = s.size T.g := by
  cases s with
  | zeros m => simp [Piece.word, size]
  | wave j => simp [Piece.word, size, Table.waveInst_length, Nat.mul_assoc, Nat.mul_comm]

theorem plan_eq : (plan T.r T.spacing).map (Piece.word T) = T.sites := by
  rw [plan, Table.sites, Table.addrProg, Table.middle, map_append, map_append, map_replicate,
    map_flatMap]
  have he (j : ℕ) :
      map (Piece.word T) (.wave j :: if j < 16 then [.zeros (16*(T.r*T.spacing))] else []) =
        T.strip j := by
    rw [Table.strip]; split <;> rfl
  simp only [he]
  rfl

variable {T}

theorem program_error (hx : x < 2^T.costExp) (hy : y < half T.costExp) (p : Bool) :
    programBit (half T.costExp) x y p 0 T.program =
      ((p && (y == half T.costExp-1) && (x == 2^T.costExp-1)) ^^
        errorBit (half T.costExp) x y p T.before (sparse T.sites)) := by
  have he : programBit (half T.costExp) x y p 0 T.program =
      (base (half T.costExp) x y p 0 (price T.program) ^^
        errorBit (half T.costExp) x y p 0 T.program) := by
    rw [errorBit, Bool.xor_left_comm, Bool.xor_self, Bool.xor_false]
  rw [he, base, T.program_cost]
  simp only [Nat.zero_add]
  rw [parity.full hx, Table.program, error_append, error_append, half,
    error_pad (k := T.costExp+1) hy, error_pad (k := T.costExp+1) hy]
  simp [price]

end UTMs.Binary14.Access

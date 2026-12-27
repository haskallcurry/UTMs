module

public import UTMs.Binary14.Compact.Transform
public import UTMs.Binary14.Compact.Signals

/-!
# Constructing program pairs without expanding long runs

The append commands use 10 and the delete commands use 11. The
parallel encoder will transform the second bit of each pair.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List

def Printed (x : Buffer) (w : Bits) := x.Holds (pairs w)

theorem Printed.app {x y : Buffer} {u v : Bits}
    (hx : Printed x u) (hy : Printed y v) : Printed (x ++ y) (u ++ v) := by
  rw [Printed, pairs_append]
  exact Buffer.Holds.app hx hy

theorem Printed.collect {f : ℕ → Buffer} {g : ℕ → Bits}
    (h : ∀ i, Printed (f i) (g i)) (i n : ℕ) :
    Printed (Buffer.collect f i n) ((range' i n).flatMap g) := by
  have hh := Buffer.collect_ok f (fun i => pairs (g i)) h i n
  simpa only [Printed, pairs, flatMap_assoc] using hh

namespace Buffer

def blank (n : ℕ) := ones (4*n)

theorem blank_ok (n : ℕ) : Printed (blank n) (idle n) := by
  suffices hh : pairs (idle n) = replicate (4*n) true by rw [Printed, hh]; exact ones_ok _
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [idle, Nat.mul_succ, Nat.add_comm, replicate_add, pairs_append, ← idle, ih,
      Nat.mul_succ, Nat.add_comm, replicate_add 4]
    rfl

def run (n : ℕ) := (literal [true,false]).copiesOf n ++ ones 2

theorem run_ok (n : ℕ) : Printed (run n) (cmds n) := by
  rw [Printed, cmds, pairs_append, pairs, flatMap_replicate]
  exact ((literal_ok [true,false]).copiesOf n).app (ones_ok 2)

def pulseProg (m n : ℕ) := run (2*m) ++ run n ++ blank 1

theorem pulseProg_ok (m n : ℕ) : Printed (pulseProg m n) (signal m n) :=
  ((run_ok _).app (run_ok _)).app (blank_ok _)

def addressProg (k w : ℕ) : Buffer :=
  match k with
  | 0 => pulseProg w 0
  | k+1 => pulseProg (2^k*w) 0 ++ addressProg k w

theorem addressProg_ok (k w : ℕ) : Printed (addressProg k w) (scan k w) := by
  induction k with
  | zero => exact pulseProg_ok _ _
  | succ k ih => exact (pulseProg_ok _ _).app ih

def marks (n : ℕ) : Bits → Buffer
  | [] => run n
  | b :: w => run (n+(!b).toNat) ++ run 2 ++ marks b.toNat w

theorem marks_ok (n : ℕ) (w : Bits) : Printed (marks n w) (paint n w) := by
  induction w generalizing n with
  | nil => exact run_ok _
  | cons b w h => exact ((run_ok _).app (run_ok 2)).app (h _)

def patternBits (s a : ℕ) (w : Bits) :=
  run 0 ++ marks 0 w ++ (run (2*a) ++ run (30*s-a))

theorem patternBits_ok (s a : ℕ) (w : Bits) :
    Printed (patternBits s a w) (tileProg s a w) :=
  ((run_ok 0).app (marks_ok _ _)).app ((run_ok _).app (run_ok _))

end Buffer

namespace Rules

variable {α : Type} (T : Rules α)

def opBits (i : ℕ) := Buffer.pulseProg (weight i*T.h) (space i*T.h)

theorem opBits_ok (i : ℕ) : Printed (T.opBits i) (T.op i) := Buffer.pulseProg_ok _ _

def ctlBits (g : ℕ) : Buffer :=
  match g with
  | 0 => Buffer.addressProg T.k T.width ++ T.opBits 0
  | 1 => T.opBits 1
  | 2 => T.opBits 2
  | 3 => T.opBits 3 ++ T.opBits 4
  | 4 => T.opBits 5
  | 5 => T.opBits 6
  | 6 => T.opBits 7
  | _ => Buffer.pulseProg 0 T.h ++ Buffer.addressProg T.k T.width

theorem ctlBits_ok (g : ℕ) : Printed (T.ctlBits g) (T.controls g) := by
  match g with
  | 0 => exact (Buffer.addressProg_ok _ _).app (T.opBits_ok 0)
  | 1 => exact T.opBits_ok 1
  | 2 => exact T.opBits_ok 2
  | 3 => exact (T.opBits_ok 3).app (T.opBits_ok 4)
  | 4 => exact T.opBits_ok 5
  | 5 => exact T.opBits_ok 6
  | 6 => exact T.opBits_ok 7
  | _+7 => exact (Buffer.pulseProg_ok _ _).app (Buffer.addressProg_ok _ _)

end Rules

end UTMs.Binary14.Compact

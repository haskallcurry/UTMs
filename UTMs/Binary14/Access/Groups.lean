module

public import UTMs.Binary14.Access.Cache

/-!
# One table lookup for a group of J tiles

Dividing a tile number by J identifies a source packet and an output
packet. The remainder indexes the code of that output packet.
-/

@[expose] public section

namespace UTMs.Binary14.Access

open List Counter

abbrev ReadGroup := ℕ → ℕ → Cache → ℕ

variable {α : Type} (T : Table α)

/-- Capture the array of labels and its rounded size once. -/
def reader (index : α → ℕ) (r : ℕ) (xs : Array α) : ReadGroup := fun j c cache =>
  match xs[(r-c%r)%r]? with
  | none => cache.defaultMask
  | some x =>
    let w := (c+index x)/r + start (T.move x) j
    let t := w/144
    let q := (140+144*t-w)/8
    let y := T.write x q t
    cache.read r (index y) (T.move y)

variable [DecidableEq α]

def groups : ReadGroup := reader T T.number T.r T.letters.toArray

theorem lookup_group {i : ℕ} (hi : i < T.spacing) (j c : ℕ) :
    T.lookup j (c*T.spacing+i) =
      match T.letters[(T.r - c%T.r)%T.r]? with
      | none => false
      | some x =>
        let w := (c+T.number x)/T.r + start (T.move x) j
        let t := w/144
        let q := (140+144*t-w)/8
        (T.code (T.write x q t))[i]?.getD false := by
  have he (v : ℕ) : (v*T.spacing + i)/T.spacing = v := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ T.spacing_pos, Nat.div_eq_of_lt hi, Nat.zero_add]
  have hw (v : ℕ) : (c*T.spacing + i + v*T.spacing)/T.g = (c+v)/T.r := by
    rw [show c*T.spacing+i+v*T.spacing = (c+v)*T.spacing+i by
      rw [Nat.add_mul]; omega, Table.g, Nat.mul_comm T.r, ← Nat.div_div_eq_div_mul, he]
  rw [Table.lookup, Table.decode, he]
  have hm : (c*T.spacing+i)%T.spacing = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  cases T.letters[(T.r - c%T.r)%T.r]? with
  | none => rfl
  | some x => simp only [hw,hm]

theorem groups_dot (j c : ℕ) (f : ℕ → Bool → ℕ) (v : ℕ) :
    dot (groups T j c (buildCache T.r T.spacing f)) v =
      parity T.spacing (fun i => dot (f i (T.lookup j (c*T.spacing+i))) v) := by
  have he := parity.congr (n := T.spacing)
    (fun i hi => congrArg (fun b => dot (f i b) v) (lookup_group T hi j c))
  simp only at he
  rw [he, groups, reader, getElem?_toArray]
  cases T.letters[(T.r - c%T.r)%T.r]? with
  | none => exact dot_sum _ (fun i => f i false) v
  | some x => exact read_dot T f _ v

end UTMs.Binary14.Access

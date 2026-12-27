module

public import UTMs.Binary14.Compact.Input

/-!
# Reading a compact packet from a physical binary word

The first row of the first column group contains the address in
big-endian order. Each address bit starts a group of four physical
cells. The rest of the packet, including the other lookup rows, is
irrelevant to the reader.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List

def readAddress : ℕ → Bits → ℕ
  | 0, _ => 0
  | k+1, w => 2^k * (w.headD false).toNat + readAddress k (w.drop 4)

theorem read_address (k x : ℕ) (hx : x < 2^k) (r : Bits) :
    readAddress k (physical (coded (address k x false)) ++ r) = x := by
  induction k generalizing x with
  | zero => rw [readAddress]; omega
  | succ k ih =>
    rw [address,coded,flatMap_cons,← coded,physical_append,append_assoc]
    have he (b : Bool) (v : Bits) : readAddress (k+1) (physical (dual b) ++ v) =
        2^k*b.toNat + readAddress k v := rfl
    rw [he,ih _ (Nat.mod_lt _ (Nat.two_pow_pos _)),bit]
    rw [Nat.pow_succ] at hx
    by_cases h : 2^k ≤ x
    · simp [h,Nat.mod_eq_sub_mod h,Nat.mod_eq_of_lt (show x-2^k < 2^k by omega)]
    · simp [h,Nat.mod_eq_of_lt (show x < 2^k by omega)]

namespace Rules

variable {α : Type} {T : Rules α} {x : α} {w : Bits}

theorem Panel.address (hw : T.Panel x w) :
    At w 0 (coded (Compact.address T.k (T.number x) false)) := by
  obtain ⟨f,_,hs,rfl⟩ := hw
  have he := hs 0 (by decide)
  rw [Signals,Nat.mul_zero,code,coded_append] at he
  have ht : At (f 0) 0 (coded (Compact.address T.k (T.number x) false)) :=
    he.trans ((At.refl _).right _)
  have hr : T.r = 1+(T.r-1) := by have := T.r_pos; omega
  rw [hr,rows_add]
  have h : rows f 0 1 = f 0 := by simp [rows]
  rw [h]; exact ht.right _

theorem Packet.address (h : T.Packet x w) :
    At (physical w) (2*T.before) (physical (coded (Compact.address T.k (T.number x) false))) := by
  obtain ⟨_,u,hu,ht⟩ := h
  obtain ⟨l,r,he,hl⟩ := ht.trans hu.address
  exact ⟨physical l,physical r,by rw [he,physical_append,physical_append],
    by rw [physical_length,hl,Nat.add_zero]⟩

def identify (T : Rules α) (w : Bits) := T.label (readAddress T.k (w.drop (2*T.before)))

theorem identify_ok (h : T.Packet x w) : T.identify (physical w) = some x := by
  obtain ⟨l,r,he,hl⟩ := h.address
  have hx := T.label_lt x
  rw [T.r_eq] at hx
  rw [identify,he,← hl,append_assoc,drop_left,read_address _ _ hx,T.recover]

end Rules

end UTMs.Binary14.Compact

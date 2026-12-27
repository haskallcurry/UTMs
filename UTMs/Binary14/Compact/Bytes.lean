module

public import UTMs.Binary14.Compact.Buffer

/-!
# Serializing an integer in tape order

The first cell occupies bit zero of the first byte. Divide large
integers in half at a byte boundary before extracting individual bytes.
This avoids repeatedly shifting a whole tape to the right by eight.
-/

@[expose] public section

namespace UTMs.Binary14.Compact.Buffer

open List

def low (n x : ℕ) := (range n).map x.testBit

def unpack (a : ByteArray) := a.data.toList.flatMap fun b => low 8 b.toNat

theorem unpack_length (a : ByteArray) : (unpack a).length = 8*a.size := by
  rw [unpack, Counter.uniform_length (m := 8) (by intro b; simp [low]), Array.length_toList,
    ByteArray.size_data]

theorem unpack_push (a : ByteArray) (x : ℕ) :
    unpack (a.push (UInt8.ofNat x)) = unpack a ++ low 8 x := by
  have hh : low 8 (UInt8.ofNat x).toNat = low 8 x := by
    apply map_congr_left
    intro i hi
    rw [UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, decide_eq_true (mem_range.mp hi),
      Bool.true_and]
  simp only [unpack, ByteArray.data_push, Array.toList_push, flatMap_append, flatMap_cons,
    flatMap_nil, append_nil, hh]

theorem low_add (n m x : ℕ) : low (n+m) x = low n x ++ low m (x >>> n) := by
  simp only [low, range_add, map_append, map_map, Function.comp_def]
  congr 2
  funext i
  exact (Nat.testBit_shiftRight _).symm

theorem low_mask (n x : ℕ) : low n (x &&& ((1 <<< n)-1)) = low n x := by
  apply map_congr_left
  intro i hi
  rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
    decide_eq_true (mem_range.mp hi), Bool.and_true]

def smallBytes : ℕ → ℕ → ByteArray → ByteArray
  | 0, _, out => out
  | n+1, x, out => smallBytes n (x >>> 8) (out.push (UInt8.ofNat x))

theorem smallBytes_ok (n x : ℕ) (out : ByteArray) :
    unpack (smallBytes n x out) = unpack out ++ low (8*n) x := by
  induction n generalizing x out with
  | zero => simp [smallBytes, low]
  | succ n ih =>
    rw [smallBytes, ih, unpack_push, append_assoc, Nat.mul_succ, Nat.add_comm (8*n), low_add]

def fillBytes (n x : ℕ) (out : ByteArray) : ByteArray :=
  if n ≤ 7 then smallBytes n x out
  else
    let j := n/2
    let front := fillBytes j (x &&& ((1 <<< (8*j))-1)) out
    fillBytes (n-j) (x >>> (8*j)) front
termination_by n
decreasing_by all_goals omega

theorem fillBytes_ok (n x : ℕ) (out : ByteArray) :
    unpack (fillBytes n x out) = unpack out ++ low (8*n) x := by
  rw [fillBytes]
  split
  · exact smallBytes_ok _ _ _
  · rw [fillBytes_ok (n-n/2), fillBytes_ok (n/2), low_mask, append_assoc, ← low_add,
      show 8*(n/2)+8*(n-n/2) = 8*n by omega]
termination_by n
decreasing_by all_goals omega

def bytes (n x : ℕ) := fillBytes n x (ByteArray.emptyWithCapacity n)

theorem bytes_ok (n x : ℕ) : unpack (bytes n x) = low (8*n) x := by
  rw [bytes, fillBytes_ok]
  rfl

theorem bytes_length (n x : ℕ) : (bytes n x).size = n := by
  have hh := congrArg List.length (bytes_ok n x)
  rw [unpack_length, low, length_map, length_range] at hh
  omega

variable {b : Buffer} {w : Bits}

theorem Holds.prefix (hb : b.Holds w) {n : ℕ} (hn : n ≤ b.size) :
    low n b.bits = w.take n := by
  rw [hb.size] at hn
  apply ext_getElem?
  intro i
  rw [low, getElem?_map, getElem?_take]
  split
  · rename_i h
    rw [getElem?_range h, Option.map_some, hb.atBit, getElem?_eq_getElem (by omega)]
    rfl
  · rw [getElem?_eq_none (by rw [length_range]; omega)]
    rfl

def tailBits (b : Buffer) (n : ℕ) := mk (b.size-n) (b.bits >>> n)

theorem Holds.tailBits (hb : b.Holds w) (n : ℕ) : (b.tailBits n).Holds (w.drop n) := by
  constructor
  · simp [Buffer.tailBits, hb.size]
  · intro i
    rw [Buffer.tailBits, Nat.testBit_shiftRight, hb.atBit, getElem?_drop]

def front (b : Buffer) := bytes (b.size/8) b.bits
def pending (b : Buffer) := b.tailBits (8*(b.size/8))

theorem pending_short (b : Buffer) : b.pending.size < 8 := by
  simp only [pending, tailBits]; omega

theorem Holds.split (hb : b.Holds w) :
    ∃ r, b.pending.Holds r ∧ unpack b.front ++ r = w := by
  refine ⟨_, hb.tailBits _, ?_⟩
  rw [front, bytes_ok, hb.prefix (by omega), take_append_drop]

def padding (n : ℕ) := (8-n%8)%8

def finish (b : Buffer) := bytes ((b.size+7)/8) b.bits

theorem Holds.finish (hb : b.Holds w) :
    unpack b.finish = w ++ replicate (padding w.length) false := by
  have hh := hb.app (zeros_ok (padding w.length))
  have he : b.size + padding w.length = 8*((b.size+7)/8) := by rw [padding, hb.size]; omega
  have hu := hh.prefix (n := 8*((b.size+7)/8)) (by exact ge_of_eq he)
  rw [take_of_length_le (by rw [length_append, length_replicate]; have := hb.size; omega)] at hu
  rw [Buffer.finish, bytes_ok]
  simpa only [show (b ++ zeros (padding w.length)).bits = b.bits by
    change b.bits ||| (0 <<< _) = _
    simp] using hu

end UTMs.Binary14.Compact.Buffer

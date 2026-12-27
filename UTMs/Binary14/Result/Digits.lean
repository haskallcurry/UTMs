module

public import UTMs.Binary14.Result.Stack

/-!
# Reading Mathlib's encoded numeral

Each cell is encoded by a fixed-length binary word. The first cell is
the stack bottom. Subsequent cells supply the bits of the output from
most significant to least significant. Splitting the number into these
fixed-length digits and accumulating the bits is primitive recursive.
-/

@[expose] public section

namespace UTMs.Binary14.Result.BinaryWords

open Binary List Primrec

theorem number_lt (bs : List Bool) : number bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [number, length_cons, Nat.pow_succ]
    have := Bool.toNat_le b
    omega

theorem number_inj {xs ys : List Bool} (hl : xs.length = ys.length) (h : number xs = number ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => exact (length_eq_zero_iff.mp hl.symm).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      rw [length_cons, length_cons] at hl
      rw [number, number] at h
      cases x <;> cases y <;> simp only [Bool.toNat_false, Bool.toNat_true] at h
      all_goals first | omega | exact congrArg _ (ih (by omega) (by omega))

variable {Γ : Type} {k : ℕ} (enc : Γ → List.Vector Bool k)

def digit (a : Γ) := number (enc a).toList

theorem digit_lt (a : Γ) : digit enc a < 2^k := by
  simpa only [digit, Vector.toList_length] using number_lt (enc a).toList

theorem digit_inj (h : Function.Injective enc) : Function.Injective (digit enc) := by
  intro a b he
  exact h (Vector.toList_injective (number_inj (by simp) he))

def packed (xs : List Γ) := number (pack enc xs)

theorem packed_cons (x : Γ) (xs : List Γ) :
    packed enc (x :: xs) = digit enc x + 2^k * packed enc xs := by
  simp only [packed, pack, flatMap_cons, number_append, Vector.toList_length, digit]

theorem packed_length {xs : List Γ} (h : ∀ x ∈ xs, 0 < digit enc x) :
    xs.length ≤ packed enc xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have ha := h x mem_cons_self
    have hb := ih (fun y hy => h y (mem_cons_of_mem _ hy))
    have hc := Nat.le_mul_of_pos_left (packed enc xs) (Nat.two_pow_pos k)
    rw [length_cons, packed_cons]; omega

/-- Only the two designated digits change the accumulator. -/
def addBit (code0 code1 a d : ℕ) :=
  if d = code0 then 2*a else if d = code1 then 2*a+1 else a

def readDigit (k code0 code1 : ℕ) (s : ℕ × ℕ) :=
  (s.1 / 2^k, addBit code0 code1 s.2 (s.1 % 2^k))

def unpack (k code0 code1 n : ℕ) := ((readDigit k code0 code1)^[n] (n, 0)).2

theorem unpack_primrec (k code0 code1 : ℕ) : Primrec (unpack k code0 code1) := by
  have hd : Primrec (readDigit k code0 code1) := by
    have hm : Primrec fun s : ℕ × ℕ => s.1 % 2^k := nat_mod.comp fst (const _)
    exact (nat_div.comp fst (const (2^k))).pair
      (Primrec.ite (Primrec.eq.comp hm (const code0)) (nat_double.comp snd)
        (Primrec.ite (Primrec.eq.comp hm (const code1)) (nat_double_succ.comp snd) snd))
  exact snd.comp (nat_iterate Primrec.id (Primrec.id.pair (const 0)) (hd.comp snd).to₂)

theorem read_one (x : Γ) (xs : List Γ) (code0 code1 v : ℕ) :
    readDigit k code0 code1 (packed enc (x :: xs), v) =
      (packed enc xs, addBit code0 code1 v (digit enc x)) := by
  simp only [readDigit, packed_cons, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt (digit_lt enc x),
    Nat.mod_eq_of_lt (digit_lt enc x), Nat.zero_add]

def foldBits (code0 code1 : ℕ) (xs : List Γ) (v : ℕ) :=
  xs.foldl (fun w x => addBit code0 code1 w (digit enc x)) v

theorem read_many (xs : List Γ) (code0 code1 v : ℕ) :
    (readDigit k code0 code1)^[xs.length] (packed enc xs, v) =
      (0, foldBits enc code0 code1 xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih =>
    rw [length_cons, Function.iterate_succ_apply, read_one, ih]; rfl

theorem unpack_eq {code0 code1 : ℕ} (h₀ : 0 < code0) (h₁ : 0 < code1)
    (xs : List Γ) (h : ∀ x ∈ xs, 0 < digit enc x) :
    unpack k code0 code1 (packed enc xs) = foldBits enc code0 code1 xs 0 := by
  have hfix (v : ℕ) : readDigit k code0 code1 (0,v) = (0,v) := by
    simp [readDigit, addBit, h₀.ne, h₁.ne]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (packed_length enc h)
  have he (v : ℕ) : (readDigit k code0 code1)^[m] (0,v) = (0,v) :=
    Function.iterate_fixed (hfix v) _
  unfold unpack
  conv_lhs =>
    arg 1
    lhs
    rw [hm, Nat.add_comm]
  rw [Function.iterate_add_apply, read_many, he]

end UTMs.Binary14.Result.BinaryWords

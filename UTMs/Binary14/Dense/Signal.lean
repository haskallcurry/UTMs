module

public import UTMs.Binary14.Dense.Window

/-!
# Reading a transposed header

The two address scans have unit row weight. The first displaces each
of the seven strips by the parent number, the last cancels it. The
eight control pulses use the same schedule as the compact compiler.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact

def digits : ℕ → List Stroke
  | 0 => [⟨1,0⟩]
  | k+1 => ⟨2^k,0⟩ :: digits k

theorem digits_ok {n : ℕ} (hn : 0 < n) (k x : ℕ) (b : Bool) :
    Scans n (digits k) (address k x b) (wake k 1 x b) (2*2^k) := by
  induction k generalizing x with
  | zero =>
    have h := Scans.one hn ⟨1,0⟩ b
    rw [Stroke.reply,replicate_zero,append_nil] at h
    exact h
  | succ k ih =>
    have h := (Scans.one hn ⟨2^k,0⟩ (bit k x b)).append (ih (x%2^k))
    rw [Stroke.reply,replicate_zero,append_nil,Stroke.cost] at h
    rw [address,wake,Nat.mul_one,Nat.pow_succ,show 2*(2^k*2) = 2*2^k+0+2*2^k by omega]
    exact h

namespace Shape

variable (S : Shape)

def op (i : ℕ) : Stroke := ⟨weight i*S.h,space i*S.h⟩

def response (y : Mark) (i : ℕ) := (S.op i).reply (ctl y.shift i)

theorem response_length (y : Mark) (i : ℕ) :
    (S.response y i).length = pulseUnits y.shift i*S.h := by
  simp only [response,op,Stroke.reply,length_append,length_replicate,pulse_length,pulseUnits,
    Nat.add_mul,Nat.mul_assoc]

def controls (g : ℕ) : List Stroke :=
  match g with
  | 0 => digits S.k ++ [S.op 0]
  | 1 => [S.op 1]
  | 2 => [S.op 2]
  | 3 => [S.op 3,S.op 4]
  | 4 => [S.op 5]
  | 5 => [S.op 6]
  | 7 => digits S.k
  | _ => [S.op 7]

def reply (y : Mark) (g : ℕ) :=
  match g with
  | 0 => wake S.k 1 y.number false ++ S.response y 0
  | 1 => S.response y 1
  | 2 => S.response y 2
  | 3 => S.response y 3 ++ S.response y 4
  | 4 => S.response y 5
  | 5 => S.response y 6
  | 7 => wake S.k 1 y.number true
  | _ => S.response y 7

def charge (g : ℕ) :=
  match g with
  | 0 => 2*S.d+28*S.h
  | 1 => 20*S.h
  | 2 => 11*S.h
  | 3 => 35*S.h
  | 4 => 6*S.h
  | 5 => 25*S.h
  | 7 => 2*S.d
  | _ => 35*S.h

theorem controls_ok (y : Mark) (g : ℕ) :
    Scans S.n (S.controls g) (y.code S.k g) (S.reply y g) (S.charge g) := by
  have hc (i : ℕ) : Scans S.n [S.op i] [ctl y.shift i] (S.response y i)
      ((2*weight i+space i)*S.h) := by
    rw [Nat.add_mul,Nat.mul_assoc]; exact Scans.one S.n_pos _ _
  have hd := digits_ok S.n_pos S.k y.number
  match g with
  | 0 => exact (hd false).append (hc 0)
  | 1 => exact hc 1
  | 2 => exact hc 2
  | 3 =>
    have he := (hc 3).append (hc 4)
    rw [← Nat.add_mul] at he
    exact he
  | 4 => exact hc 5
  | 5 => exact hc 6
  | 7 => exact hd true
  | 6 | _+8 => exact hc 7

def fill (g : ℕ) : Stroke :=
  if g = 0 then ⟨S.early,4*S.f-S.d-S.early⟩
  else if g = 7 then ⟨S.late,S.after⟩
  else ⟨0,0⟩

def head (y : Mark) (g : ℕ) := S.reply y g ++ (S.fill g).bits

theorem wake_lengths (y : Mark) (hy : y.number < S.n) :
    (wake S.k 1 y.number false).length = S.d+y.number ∧
    (wake S.k 1 y.number true).length+y.number = 2*S.d := by
  simpa only [Nat.mul_one,d] using wake_length S.k 1 y.number (hy.trans_le S.address_fits)

theorem head_length (y : Mark) (hy : y.number < S.n) {g : ℕ} (hg : g < 7) :
    (S.head y g).length = leadUnits y.shift g*S.h+(if g = 0 then y.number else 0) := by
  rw [head,length_append,Stroke.bits,length_append,length_replicate,length_replicate]
  match g with
  | 0 =>
    rw [reply,length_append,response_length,(S.wake_lengths y hy).1]
    change _ + (S.early+(4*S.f-S.d-S.early)) = (2+pulseUnits y.shift 0)*S.h+y.number
    rw [Nat.add_mul]
    have := S.early_le
    have := show S.h = 2*S.f from rfl
    omega
  | 1 | 2 | 3 | 4 | 5 | 6 =>
    simp only [reply,leadUnits,length_append,response_length,Nat.add_mul,Nat.succ_ne_zero,
      ↓reduceIte,Nat.add_zero,fill]
    rfl
  | _+7 => omega

theorem last_length (y : Mark) (hy : y.number < S.n) :
    (S.head y 7).length+y.number = 5*S.h := by
  rw [head,length_append,Stroke.bits,length_append,length_replicate,length_replicate]
  change (wake S.k 1 y.number true).length + (S.late+S.after) + _ = _
  rw [h]
  have := (S.wake_lengths y hy).2
  have := S.after_eq
  omega

end Shape

end UTMs.Binary14.Dense

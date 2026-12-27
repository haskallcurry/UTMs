module

public import UTMs.Binary14.Input

/-!
# Reading a numerical result from the halted tape

At the unique halt C0 there is a zero immediately left of the head.
Starting one cell farther left, count the consecutive ones. This length
contains a power-of-two scale factor. The final counter value of 17
makes the remaining multiplier odd, so the scale is recoverable without
knowing the source program.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open List State StateTransition

def gap (t : Tape Bool) := (t.left.tail.takeWhile id).length

def oddPart (n : ℕ) : ℕ :=
  if h : 0 < n ∧ n % 2 = 0 then oddPart (n/2) else n
termination_by n
decreasing_by exact Nat.div_lt_self h.1 (by decide)

theorem oddPart_scale (m d : ℕ) (h : m % 2 = 1) :
    oddPart (m * 2^d) = m := by
  induction d with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one, oddPart, dite_eq_right (by omega)]
  | succ d ih =>
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    have hp := Nat.mul_pos (show 0 < m by omega) (Nat.two_pow_pos d)
    rw [oddPart, dite_eq_left (by omega), Nat.mul_div_cancel _ (by decide), ih]

/-- Recover the number of packet operations, including the initial offset. -/
def clock (t : Tape Bool) := oddPart (gap t - 3) / 18

theorem clock_eq (t : Tape Bool) (n d : ℕ) (h : gap t = (18*n + 17)*2^d + 3) :
    clock t = n := by
  rw [clock, h, Nat.add_sub_cancel, oddPart_scale _ _ (by omega)]
  omega

/-- Drop the leading ten bits. These encode the cost of the simulation. -/
def decode (t : Tape Bool) :=
  let n := clock t
  n % 2^(n.log2 - 9)

theorem decode_eq {t : Tape Bool} {v d : ℕ} (h : clock t = 856*2^d + v)
    (hv : v < 2^d) : decode t = v := by
  have he : (clock t).log2 = d+9 := by
    apply (Nat.log2_eq_iff (by omega)).mpr
    rw [Nat.pow_succ 2 (d+9), Nat.pow_add 2 d 9, show (2:ℕ)^9 = 512 from rfl]
    omega
  dsimp only [decode]
  rw [he, Nat.add_sub_cancel, h, Nat.add_comm, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt hv]

theorem gap_ones (n : ℕ) (l : List Bool) :
    ((replicate n true ++ false :: l).takeWhile id).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [replicate_succ, cons_append, takeWhile_cons_of_pos rfl, length_cons, ih]

/-- Exact location of the head and the old marker on an unsuccessful deletion. -/
theorem empty_result (g : ℕ) (l : List Bool) :
    Reaches step (fwd D l (queue g []))
      (⟨C, false :: (replicate (g+1) true ++ l), false, []⟩ : Config) := by
  induction g generalizing l with
  | zero => exact .head rfl (.single rfl)
  | succ g ih =>
    rw [queue_succ, replicate_succ' (n := g+1), append_assoc]
    exact .head rfl (ih (true :: l))

theorem empty_run {d : ℕ} {rest : List Bool} (hw : (true :: rest).length = 2^d)
    (t g : ℕ) :
    ∃ c ∈ eval step (running d t g (true :: rest) []), gap c.tape = g+3 := by
  have hs := (next_command d t true rest (queue (g+2) []) hw).to_reflTransGen.trans
    (empty_result (g+2) _)
  exact ⟨_, mem_eval.mpr ⟨hs, rfl⟩, gap_ones (g+3) _⟩

end UTMs.Binary14.Result

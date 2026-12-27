module

public import UTMs.Binary14.Dense.Stats

/-!
# Counting zeros in the initial queue

Each initial packet stores just one copy of each signal. The binary
address and its complement contribute k+1 ones. Each extra counter
unit contributes four more.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact Motion.Columns

theorem spread_ones (n : ℕ) (bs : Bits) : (spread n bs).count true = bs.count true := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [spread,flatMap_cons,count_append,← spread,ih]
    simp [count_cons,count_replicate,Nat.add_comm]

theorem initial_ones (S : Shape) (y : Mark) :
    (S.initial y).count true = S.k+1+4*y.shift.code := by
  have ha := addresses S.k y.number
  have hc := controls y.shift
  have he (g : ℕ) :
      (S.initialGroup y g).count true = (y.code S.k g).count true := by
    rw [Shape.initialGroup,count_append,spread_ones]
    simp [count_replicate]
  rw [Shape.initial,count_flatMap]
  simp only [Function.comp_def,he,show range 8 = [0,1,2,3,4,5,6,7] by rfl,map_cons,map_nil,sum_cons,
    sum_nil,Mark.code,count_append,count_bit,count_nil]
  omega

variable {α : Type} (T : Rules α)

theorem packet_ones (x : α) : ((frame T).packet x).count true =
    (book T).shape.k+1+4*(T.move x).code := by
  rw [packet,Book.packet,count_append,count_append,initial_ones]
  simp [count_replicate,mark]

def ones (B : Book) (xs : List Mark) :=
  xs.length*(B.shape.k+1) + 4*(xs.map (fun x => x.shift.code)).sum

theorem ones_ok (xs : List α) :
    (xs.flatMap (frame T).packet).count true = ones (book T) (xs.map (mark T)) := by
  induction xs with
  | nil => simp [ones]
  | cons x xs ih =>
    rw [flatMap_cons,count_append,packet_ones,ih,ones,ones,map_cons,length_cons,map_cons,
      sum_cons,Nat.succ_mul (List.length _),Nat.mul_add 4 _ _]
    change _ = _ + (4*(T.move x).code+_)
    omega

def payloadCells (S : Shape) (m q : ℕ) := 312*S.h*m+q*(2*(39*S.h))

def zeroCount (B : Book) (xs : List Mark) (q : ℕ) :=
  156*B.shape.h*xs.length+q*(39*B.shape.h)-ones B xs

theorem cells_ok (c : Counter.Cfg α) :
    ((frame T).payload c).length = payloadCells (book T).shape c.data.length c.pos :=
  (frame T).payload_length c

theorem zeros_ok (c : Counter.Cfg α) :
    ((frame T).payload c).count false = zeroCount (book T) (c.data.map (mark T)) c.pos := by
  have he (w : Bits) : w.count false = w.length-w.count true := by
    have hh := Motion.Stats.ofBits_size w
    rw [Motion.Stats.size,Motion.Stats.ofBits_zeros,Motion.Stats.ofBits_ones] at hh
    omega
  rw [Frame.payload,Motion.zeros_count,he,length_append,count_append,ones_ok,length_replicate,
    Counter.uniform_length (fun x => ((frame T).packet_ok x).1),zeroCount,length_map]
  simp only [count_replicate]
  rfl

end UTMs.Binary14.Dense

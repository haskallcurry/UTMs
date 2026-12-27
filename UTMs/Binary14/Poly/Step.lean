module

public import UTMs.Binary14.Poly.Loop

/-!
# One transition of the source machine

The filtered records give exactly the two halves of the source tape
including represented blanks. The memory length increases by one.
Its clock length remains the least power of two covering the memory.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List Parity

def depth (n : ℕ) := Nat.clog 2 n

def capacity (n : ℕ) := 2 ^ depth n

theorem covers (n : ℕ) : n ≤ capacity n := Nat.le_pow_clog (by decide) _

theorem capacity_le (n : ℕ) : capacity n ≤ 2*n+1 := by
  by_cases hn : 1 < n
  · have h := Nat.pow_pred_clog_lt_self 2 hn
    have hg := Nat.clog_pos (show 1 < 2 by decide) hn
    rw [capacity,depth,← Nat.succ_pred_eq_of_pos hg,Nat.pow_succ]
    omega
  · rw [capacity,depth,Nat.clog_of_right_le_one (by omega),Nat.pow_zero]
    omega

theorem depth_mono {m n : ℕ} (h : m ≤ n) : depth m ≤ depth n := Nat.clog_mono_right 2 h

theorem capacity_mono {m n : ℕ} (h : m ≤ n) : capacity m ≤ capacity n :=
  Nat.pow_le_pow_right (by decide) (depth_mono h)

theorem next_depth (n : ℕ) : nextDepth n (depth n) = depth (n+1) := by
  unfold nextDepth depth
  split
  · rename_i h
    have h₁ := (Nat.clog_lt_clog_succ_iff (show 1 < 2 by decide)).mpr h.symm
    have h₂ : Nat.clog 2 (n+1) ≤ Nat.clog 2 n + 1 := by
      apply Nat.clog_le_of_le_pow
      rw [Nat.pow_succ]
      have := Nat.two_pow_pos (Nat.clog 2 n)
      omega
    omega
  · rename_i h
    exact (Nat.clog_eq_clog_succ_iff (show 1 < 2 by decide)).mpr (Ne.symm h)

variable {Q : Type}

def size (c : Binary.Config Q) := c.tape.left.length + c.tape.right.length

def load (c : Binary.Config Q) :=
  c.tape.left.map (Value.bit .left) ++ c.tape.right.map (Value.bit .right)

def Stores (c : Binary.Config Q) (w : List Value) :=
  c.tape.left = stack .left w ∧ c.tape.right = stack .right w

theorem load_size (c : Binary.Config Q) : (load c).length = size c := by simp [size,load]

theorem stack_of_bits (d e : Dir) (xs : List Bool) :
    stack d (xs.map (Value.bit e)) = if d = e then xs else [] := by
  induction xs with
  | nil => simp [stack]
  | cons b xs ih =>
    rw [map_cons,stack_cons,ih]
    by_cases h : d = e <;> simp [h,Value.readAt]

theorem load_stores (c : Binary.Config Q) : Stores c (load c) := by
  have happ (d : Dir) (u v : List Value) : stack d (u ++ v) = stack d u ++ stack d v :=
    filterMap_append
  simp [Stores,load,happ,stack_of_bits]

variable {c : Binary.Config Q} {w : List Value} {m : List Record} {t : List Bool}

theorem update_stores (a : Binary.Action Q) (h : Ready a.move w 0 m t) (hw : Stores c w) :
    Stores (Binary.execute c.tape a) (updated a m) ∧
    (Binary.execute c.tape a).tape.read = (stack a.move w).headD false := by
  obtain ⟨_,h₁,h₂⟩ := h.first.pop h.pick
  rw [h.data] at h₁ h₂
  rcases a with ⟨x,d,q⟩
  rcases hw with ⟨hl,hr⟩
  cases d <;> simp only [other] at h₁ h₂ <;>
    simp [Stores,Binary.execute,Tape.move,Tape.atLeft,Tape.atRight,updated,
      stack_cons,other,Value.readAt,h₁,h₂,hl,hr]

variable (M : Binary.Machine Q)

def control (c : Binary.Config Q) : Control Q := ⟨c.state,c.tape.read,.check⟩

def memory (c : Binary.Config Q) (w : List Value) :=
  beginRow (direction M c.state c.tape.read) w (depth w.length)

def config (c : Binary.Config Q) (w : List Value) (p : Bool) :=
  Controller.start p (control c) (memory M c w)

def target := (machine M).gate

theorem memory_size (c : Binary.Config Q) (w : List Value) :
    (memory M c w).length = w.length + capacity w.length := begin_length _ _ _

def budget (n : ℕ) := 36*((3*depth n+3)*(n+capacity n+2))

/-- The amount to add for one source move. n counts all records, a
counts live records in the direction of motion, and x is the newly
scanned bit. Two operations are deferred when the clock doubles. -/
def amount (n a : ℕ) (x : Bool) :=
  let k := depth n
  let c := capacity n
  28*((3*k+3)*(n+c+1)+1) + 2*(c + n + splits k a + x.toNat) +
    6*(1 + (capacity (n+1)-c))

def carry (n : ℕ) := decide (n = capacity n)

def towards (d : Dir) (c : Binary.Config Q) :=
  match d with
  | .left => c.tape.left.length
  | .right => c.tape.right.length

theorem towards_stack (hw : Stores c w) (d : Dir) :
    towards d c = (stack d w).length := by cases d <;> simp [towards,hw.1,hw.2]

def increment (n : ℕ) (c c' : Binary.Config Q) :=
  amount n (towards (direction M c.state c.tape.read) c) c'.tape.read

variable [DecidableEq Q]

theorem one {c' : Binary.Config Q} (hw : Stores c w) (hc : M.step c = some c') (b : Bool) :
    ∃ v, Stores c' v ∧ v.length = w.length+1 ∧ ∃ n, 0 < n ∧ n ≤ budget w.length ∧ n%2 = 0 ∧
      n + 2*(carry w.length).toNat = 2*b.toNat + increment M w.length c c' ∧
      runFor (target M).rules.tick n (config M c w b) = some (config M c' v (carry w.length)) := by
  obtain ⟨a,ha,he⟩ := Option.map_eq_some_iff.mp hc
  change M.table c.state c.tape.read = some a at ha
  subst c'
  obtain ⟨m,t,ht,h,h₁⟩ := loop ha (ready a.move w (depth w.length) (covers _))
  rw [ticks,length_replicate] at ht
  have h₂ := update_row ha h ht
  obtain ⟨hs,hb⟩ := update_stores a h hw
  have hl : (updated a m).length = w.length+1 := (update_length a m).trans (congrArg _ h.length)
  obtain ⟨n,h₀,hn,hp,hc,hr⟩ := h₁.trans h₂ b
  have hd : direction M c.state c.tape.read = a.move := by rw [direction,ha]; rfl
  rw [ht,← show capacity w.length = 2 ^ depth w.length from rfl] at hc hr
  refine ⟨_,hs,hl,n,h₀,?_,hp,?_,?_⟩
  · rw [ticks,length_replicate,ht] at hn
    unfold budget capacity
    simp only [Nat.add_mul,Nat.mul_add] at hn ⊢
    omega
  · rw [row_length,length_map,ticks,length_replicate,begin_length,hl,next_depth,selection,
      initial_pick,initial_count] at hc
    rw [increment,amount,hd,towards_stack hw,hb]
    have hs : marks Record.size m ≤ 1 := h.size
    have := Nat.two_pow_pos (depth w.length)
    have hcap : capacity w.length ≤ capacity (w.length+1) := capacity_mono (by omega)
    simp only [carry,capacity,Nat.add_mul] at hc hcap ⊢
    omega
  · rw [config,config,memory,memory,control,control,hl,hb,hd,← next_depth]
    exact hr

end UTMs.Binary14.Poly

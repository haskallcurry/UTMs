module

public import UTMs.Binary13.Scale

/-!
# Four-token blocks

The two standard blocks STST and TSST each have fourteen bits.
Their prefix parities differ exactly at positions 1 and 3. Seven
groups of four tokens also have a short and a long representation.
-/

@[expose] public section

namespace UTMs.Binary13

open List

def tile (b : Bool) : List Bool := [!b,b,true,false]
def short : List Bool := replicate 28 true
def long : List Bool := replicate 28 false

/-- n physical blocks and m groups of four tokens. -/
structure Shape (x : List Bool) (n m : ℕ) : Prop where
  bits : (raw x).length = 14*n
  count : x.length = 4*m
  even : zeros (raw x) = false

theorem tile_shape (b : Bool) : Shape (tile b) 1 1 := by cases b <;> exact ⟨rfl,rfl,rfl⟩
set_option maxRecDepth 4096 in
theorem short_shape : Shape short 6 7 := ⟨rfl,rfl,rfl⟩
set_option maxRecDepth 4096 in
theorem long_shape : Shape long 8 7 := ⟨rfl,rfl,rfl⟩

variable {x y : List Bool} {n m n' m' i : ℕ} {b : Bool}

namespace Shape

theorem append (h : Shape x n m) (g : Shape y n' m') : Shape (x ++ y) (n+n') (m+m') := by
  constructor
  · rw [raw_append,length_append,h.bits,g.bits,Nat.mul_add]
  · rw [length_append,h.count,g.count,Nat.mul_add]
  · rw [raw_append,zeros_append,h.even,g.even]; rfl

theorem cast (h : Shape x n m) (hn : n = n') (hm : m = m') : Shape x n' m' := hn ▸ hm ▸ h

theorem many (h : Shape x n m) (k : ℕ) : Shape (copies k x) (k*n) (k*m) := by
  constructor
  · rw [raw_copies,copies_length,h.bits]; ring
  · rw [copies_length,h.count]; ring
  · rw [raw_copies]; exact zeros_copies h.even k

theorem skip (h : Shape x n m) (y : List Bool) (k : ℕ) :
    signature (x ++ y) (4*m+k) = signature y k := by
  rw [← h.count,sig_right,h.even,Bool.false_xor]

end Shape

/-- A block at a known physical position with even parity on entry. -/
def Paint (x : List Bool) (i : ℕ) (b : Bool) :=
  ∃ a c, raw x = a ++ raw (tile b) ++ c ∧ a.length = 14*i ∧ zeros a = false

namespace Paint

theorem tile (b : Bool) : Paint (Binary13.tile b) 0 b :=
  ⟨[],[],by rw [nil_append,append_nil],rfl,rfl⟩

theorem left (h : Paint x i b) (y : List Bool) : Paint (x ++ y) i b := by
  obtain ⟨a,c,he,ha,hz⟩ := h
  exact ⟨a,c ++ raw y,by rw [raw_append,he,append_assoc],ha,hz⟩

theorem right (h : Paint y i b) (g : Shape x n m) : Paint (x ++ y) (n+i) b := by
  obtain ⟨a,c,he,ha,hz⟩ := h
  refine ⟨raw x ++ a,c,?_,?_,?_⟩
  · simp only [raw_append,he,append_assoc]
  · rw [length_append,g.bits,ha,Nat.mul_add]
  · rw [zeros_append,g.even,hz]; rfl

theorem cast (h : Paint x i b) {j : ℕ} (he : i = j) : Paint x j b := he ▸ h

theorem sample (h : Paint x i b) {j : ℕ} (hj : j ≤ 14) :
    phase (raw x) (14*i+j) = phase (raw (Binary13.tile b)) j := by
  obtain ⟨a,c,he,ha,hz⟩ := h
  rw [he,append_assoc,← ha,phase_right,hz,Bool.false_xor,phase_left]
  simpa only [(tile_shape _).bits,Nat.mul_one] using hj

theorem fence (h : Paint x i b) :
    phase (raw x) (14*(i+1)-3) = true := by
  rw [show 14*(i+1)-3 = 14*i+11 by omega,h.sample (by decide)]
  cases b <;> rfl

theorem probe (h : Paint x i b) (t : Bool) :
    (!phase (raw x) (14*i+(if t then 1 else 3))) = (t ^^ b) := by
  rw [h.sample (by cases t <;> decide)]
  cases b <;> cases t <;> rfl

end Paint

def strip : ℕ → (ℕ → Bool) → List Bool
  | 0, _ => []
  | k+1, f => strip k f ++ tile (f k)

theorem strip_shape (k : ℕ) (f : ℕ → Bool) : Shape (strip k f) k k := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih => exact ih.append (tile_shape _)

theorem strip_paint (f : ℕ → Bool) (hi : i < n) : Paint (strip n f) i (f i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [strip]
    by_cases h : i < n
    · exact (ih h).left _
    · have he : i = n := by omega
      subst i
      exact (Paint.tile _).right (strip_shape n _)

theorem strip_sig (f : ℕ → Bool) (hi : i < n) {j : ℕ} (hj : j ≤ 4) :
    signature (strip n f) (4*i+j) = signature (tile (f i)) j := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [strip]
    by_cases h : i < n
    · rw [sig_left (hi := by rw [(strip_shape _ _).count]; omega),ih h]
    · have he : i = n := by omega
      subst i
      exact (strip_shape n _).skip _ _

def ground (k : ℕ) := strip k (fun _ => false)

theorem ground_shape (k : ℕ) : Shape (ground k) k k := strip_shape _ _
theorem ground_paint (hi : i < n) : Paint (ground n) i false :=
  strip_paint (fun _ => false) hi

end UTMs.Binary13

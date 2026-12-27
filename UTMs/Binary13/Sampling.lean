module

public import UTMs.Binary13.Period

/-!
# Programming by sampling parity

Group boundaries sample the cumulative zero parity of the input.
On the output this is the parity of the number of short tokens.
The last boundary is always the end of the period.
-/

@[expose] public section

namespace UTMs.Binary13

open List

def phase (x : List Bool) (i : ℕ) := zeros (x.take i)

def signature (y : List Bool) (i : ℕ) := zeros (raw (y.take i))

theorem phase_left (x y : List Bool) {i : ℕ} (hi : i ≤ x.length) :
    phase (x ++ y) i = phase x i := by rw [phase,take_append_of_le_length hi]; rfl

theorem phase_right (x y : List Bool) (i : ℕ) :
    phase (x ++ y) (x.length+i) = (zeros x ^^ phase y i) := by
  rw [phase,take_add,take_left,drop_left,zeros_append]; rfl

theorem sig_left (x y : List Bool) {i : ℕ} (hi : i ≤ x.length) :
    signature (x ++ y) i = signature x i := by rw [signature,take_append_of_le_length hi]; rfl

theorem sig_right (x y : List Bool) (i : ℕ) :
    signature (x ++ y) (x.length+i) = (zeros (raw x) ^^ signature y i) := by
  rw [signature,take_add,take_left,drop_left,raw_append,zeros_append]; rfl

structure Probes (m L : ℕ) where
  cut : ℕ → ℕ
  pos : ∀ i, i < m → 0 < cut i
  bound : ∀ i, i < m → cut i < L
  ordered : ∀ i j, i < j → j < m → cut i < cut j

namespace Probes

def partition : ℕ → ℕ → (ℕ → ℕ) → List ℕ
  | 0, _, _ => []
  | 1, L, _ => [L]
  | m+2, L, f => f 0 :: partition (m+1) (L - f 0) (fun j => f (j+1) - f 0)

variable {m L : ℕ}

def rest (p : Probes (m+2) L) : Probes (m+1) (L-p.cut 0) where
  cut j := p.cut (j+1) - p.cut 0
  pos := by intro i hi; exact Nat.sub_pos_of_lt (p.ordered _ _ (by omega) (by omega))
  bound := by
    intro i hi
    have := p.ordered 0 (i+1) (by omega) (by omega)
    have := p.bound (i+1) (by omega)
    omega
  ordered := by
    intro i j hi hj
    have := p.ordered 0 (i+1) (by omega) (by omega)
    have := p.ordered (i+1) (j+1) (by omega) (by omega)
    omega

def groups (p : Probes m L) := partition m L p.cut

theorem sizes (p : Probes m L) (hm : 0 < m) : p.groups.sum = L ∧ p.groups.length = m := by
  induction m generalizing L with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [groups,partition]
    | succ m =>
      have he : p.groups = p.cut 0 :: p.rest.groups := rfl
      obtain ⟨hl,hn⟩ := ih p.rest (by omega)
      have := p.bound 0 (by omega)
      rw [he,sum_cons,length_cons,hl,hn]
      omega

def period (p : Probes m L) (hm : 0 < m) (d : ℕ) (hd : L+m = 2^d) : Period :=
  ⟨p.groups,d,by rw [(p.sizes hm).1,(p.sizes hm).2,hd]⟩

theorem reads (p : Probes m L) (hm : 0 < m) (x y : List Bool)
    (hx : x.length = L) (hy : y.length = m) (hz : zeros x = zeros (raw y))
    (hs : ∀ j, j+1 < m → phase x (p.cut j) = signature y (j+1)) :
    Reads p.groups x y := by
  induction m generalizing L x y with
  | zero => omega
  | succ m ih =>
    cases y with
    | nil => simp at hy
    | cons b y =>
      have hb := p.bound 0 (by omega)
      rw [length_cons] at hy
      rw [raw_cons,zeros_append,zeros_token] at hz
      cases m with
      | zero =>
        have he : y = [] := by apply eq_nil_of_length_eq_zero; omega
        subst y
        simp [zeros] at hz
        subst b
        have hne : x ≠ [] := by intro h; rw [h,length_nil] at hx; omega
        simpa only [groups,partition,append_nil,hx] using (Reads.cons hne .nil)
      | succ m =>
        let a := x.take (p.cut 0)
        let v := x.drop (p.cut 0)
        have ha : a.length = p.cut 0 := by simp [a,hx,min_eq_left hb.le]
        have hv : v.length = L-p.cut 0 := by simp [v,hx]
        have hs0 : zeros a = b := by
          have h := hs 0 (by omega)
          simpa [a,phase,signature] using h
        have he : a ++ v = x := take_append_drop _ _
        have hz' : zeros v = zeros (raw y) := by
          rw [← he,zeros_append,hs0] at hz
          simpa using hz
        have hr : ∀ j, j+1 < m+1 → phase v (p.rest.cut j) = signature y (j+1) := by
          intro j hj
          have ht := hs (j+1) (by omega)
          have ho := p.ordered 0 (j+1) (by omega) (by omega)
          have hn : p.cut (j+1) = a.length + p.rest.cut j := by
            simp only [rest,ha]; omega
          rw [← he,hn,phase_right,hs0,signature,take_succ_cons,raw_cons,
            zeros_append,zeros_token] at ht
          simpa [signature] using ht
        have ht := ih p.rest (by omega) v y hv (by omega) hz' hr
        have hne : a ≠ [] := by
          have := p.pos 0 (by omega)
          intro h; rw [h,length_nil] at ha; omega
        have ho := Reads.cons hne ht
        rw [ha,he,hs0] at ho
        exact ho

end Probes

end UTMs.Binary13

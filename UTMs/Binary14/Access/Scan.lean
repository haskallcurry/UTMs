module

public import UTMs.Binary14.Access.Sparse

/-!
# Reading a program bit from the compact list

Odd packed indices use only the site lengths. At even indices the
zeros make no contribution, leaving just the fixed words.
-/

@[expose] public section

namespace UTMs.Binary14.Access

open List Words Result Counter

structure Shape where
  r : ℕ
  J : ℕ
  S : ℕ
  n : ℕ
  sites : List Piece

def Shape.H (L : Shape) := L.n + L.n
def Shape.g (L : Shape) := L.r * L.J
def Shape.before (L : Shape) := 140 * (16 * L.g)

variable {α : Type} (T : Table α)

def shape : Shape :=
  ⟨T.r, T.spacing, 2^T.costExp, half T.costExp, plan T.r T.spacing⟩

/-- Two masks, the first row of the word, its size and its number. -/
abbrev Wave := ℕ → ℕ → ℕ → ℕ → ℕ → Bool

def scan (L : Shape) (wave : Wave) (x y : ℕ) (p : Bool) :
    ℕ → Bool → List Piece → Bool
  | _, acc, [] => acc
  | a, acc, s :: ss =>
    let m := s.size L.g
    let b := if p then odd L.S L.n x y a m
      else match s with
      | .zeros _ => false
      | .wave j => wave x y a m j
    scan L wave x y p (a+m+16) (acc ^^ b) ss

def bit (L : Shape) (wave : Wave) (i : ℕ) : Bool :=
  let x := i / L.H
  let y := i % L.H / 2
  let p := i%2 == 1
  if x == 0 then false
  else scan L wave x y p L.before (p && (y == L.n-1) && (x == L.S-1)) L.sites

variable [DecidableEq α]

def Correct (wave : Wave) : Prop :=
  ∀ x y a m j, m = width j * T.g * weight j → y < half T.costExp →
    a+m < 2^T.costExp → j < 17 →
    wave x y a m j = change (half T.costExp) x y false a (T.waveInst j)

def InRange : Piece → Prop
  | .zeros _ => True
  | .wave j => j < 17

theorem in_range (r J : ℕ) : ∀ s ∈ plan r J, InRange s := by
  intro s hs
  simp only [plan, mem_append, mem_replicate, mem_flatMap, mem_range] at hs
  rcases hs with ((⟨_,rfl⟩|⟨j,hj,h⟩)|⟨_,rfl⟩)
  · trivial
  · rcases mem_cons.mp h with rfl|h
    · exact hj
    · split at h
      · obtain rfl := mem_singleton.mp h
        trivial
      · contradiction
  · trivial

variable {T} {wave : Wave} {x y a : ℕ}

theorem scan_eq (good : Correct T wave) (hx : x < 2^T.costExp)
    (hy : y < half T.costExp) (p : Bool) (acc : Bool) {ss : List Piece}
    (hs : ∀ s ∈ ss, InRange s)
    (ha : a + price (sparse (ss.map (Piece.word T))) ≤ 2^T.costExp) :
    scan (shape T) wave x y p a acc ss =
      (acc ^^ errorBit (half T.costExp) x y p a (sparse (ss.map (Piece.word T)))) := by
  induction ss generalizing a acc with
  | nil => simp [scan, sparse, error_nil]
  | cons s ss ih =>
    rw [map_cons] at ha
    have hc : price (sparse (s.word T :: map (Piece.word T) ss)) =
        (s.word T).length + 16 + price (sparse (ss.map (Piece.word T))) := by
      rw [sparse, flatMap_cons, cons_append, price_cons, price_append, ← sparse,
        show price (pad 15) = 15 by rfl]
      omega
    rw [hc, Piece.length] at ha
    have hm : a + s.size T.g < 2^T.costExp := by omega
    have hw : (s.word T).length ≤ half T.costExp := by
      rw [Piece.length]; have := half_gt T.costExp; omega
    have h₁ := hs s (by simp)
    have h₂ : ∀ u ∈ ss, InRange u := fun u hu => hs u (mem_cons_of_mem _ hu)
    have hu : a+s.size T.g+16 + price (sparse (ss.map (Piece.word T))) ≤ 2^T.costExp := by omega
    rw [scan.eq_def, map_cons, half, sparse_cons (k := T.costExp+1) hy, Piece.length]
    change (scan (shape T) wave x y p (a+s.size T.g+16) _ _) = _
    rw [ih _ h₂ hu, Bool.xor_assoc]
    congr 2
    cases p with
    | true =>
      have he := odd_eq (k := T.costExp+1) hx hy
        (by rwa [Piece.length] : a+(s.word T).length < 2^T.costExp) hw
      rw [Piece.length] at he
      exact he
    | false =>
      cases s with
      | zeros m => exact (change_zero m _ _ _ _).symm
      | wave j => exact good x y a _ j rfl hy hm h₁

theorem bit_eq (good : Correct T wave) {i : ℕ} (hi : i < 2^depth T.costExp) :
    (Encoding.program T)[i]? = some (bit (shape T) wave i) := by
  let L := shape T
  have hn : L.n = half T.costExp := rfl
  have hH : L.H = 2^(T.costExp+2) := by
    rw [Shape.H, hn, half, Nat.pow_succ 2 (T.costExp+1), Nat.mul_two]
  have hp : 0 < L.H := hH ▸ Nat.two_pow_pos _
  let x := i / L.H
  let y := i % L.H / 2
  let p := i % 2 == 1
  have hx : x < 2^T.costExp := (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [hH]; rwa [depth, Nat.pow_add] at hi)
  have he := Nat.div_add_mod i L.H
  rw [← show x = i / L.H from rfl, Shape.H] at he
  have hy : y < half T.costExp := by
    have hu := Nat.mod_lt i hp
    change i%L.H/2 < _
    rw [Shape.H, hn] at hu ⊢
    omega
  by_cases h : x = 0
  · rw [bit, ite_eq_left (show (i/L.H == 0) = true by exact beq_iff_eq.mpr h)]
    apply first_row
    rw [h, Nat.mul_zero, Nat.zero_add] at he
    have hu := Nat.mod_lt i hp
    rw [Shape.H] at hu
    rw [← hn]
    omega
  have pe : pos (half T.costExp) x y p = i := by
    change (L.n+L.n)*x + (2*(i%(L.n+L.n)/2)+p.toNat) = i
    have hmod : i%2 = (i%(L.n+L.n))%2 := by
      have hd : 2 ∣ L.n+L.n := ⟨L.n,by omega⟩
      exact (Nat.mod_mod_of_dvd i hd).symm
    by_cases h₁ : i%2 = 1
    · simp [p,h₁]; omega
    · rw [show p = false by exact beq_eq_false_iff_ne.mpr h₁, Bool.toNat_false]; omega
  have hb : T.before + price (sparse ((plan T.r T.spacing).map (Piece.word T))) ≤ 2^T.costExp := by
    rw [plan_eq, ← T.program_cost, Table.program, price_append, price_append]
    simp [price]
  have hh := scan_eq good hx hy p (p && (y == half T.costExp-1) && (x == 2^T.costExp-1))
    (in_range T.r T.spacing) hb
  rw [plan_eq] at hh
  rw [← pe, program_bit T hx hy p, program_error hx hy p, pe]
  rw [bit, ite_eq_right (by simpa only [beq_iff_eq] using h : ¬(i/L.H == 0) = true)]
  exact congrArg some hh.symm

end UTMs.Binary14.Access

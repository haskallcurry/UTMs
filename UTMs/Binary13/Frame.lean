module

public import UTMs.Binary13.Bands

/-!
# Framing a shared interior

All packets have the same number of tokens. A variable physical
prefix shifts their common interior by the address of the letter.
The suffix compensates for that shift, with room for a signal.
-/

@[expose] public section

namespace UTMs.Binary13

open List

def field (piece : List Bool) (n i : ℕ) := copies i piece ++ ground (n-7*i)

namespace Scale

def front (S : Scale) := 4*S.u
def back (S : Scale) := 4*(114*S.u+64*S.w)
def middle (S : Scale) := 4*(S.interior*S.u)

theorem split_m (S : Scale) : S.m = S.front+S.middle+S.back := by
  have hh : S.interior+115 = 2*S.r := by unfold interior; have := S.large; omega
  have he := congrArg (· * S.u) hh
  rw [Nat.add_mul] at he
  unfold m front middle back
  omega

end Scale

namespace Address

variable {S : Scale} {A E : Type} (K : Address S A E)

def shrink (x : Face A) (e e' : Option E) := 64*S.w+K.base x+K.fine e-K.fine e'

def pre : Cell A E → List Bool
  | .normal x _ _ => field long S.u (K.base x)
  | .grow => ground S.u
  | .drain => S.dFront

def post : Cell A E → List Bool
  | .normal x e e' => field short (114*S.u+64*S.w) (K.shrink x e e')
  | .grow => S.gBack
  | .drain => S.dBack

def start : Cell A E → ℕ
  | .normal x _ _ => S.u+K.base x
  | .grow => S.u
  | .drain => S.u+1800

def finish : Cell A E → ℕ
  | .normal x e e' => 114*S.u+64*S.w-K.shrink x e e'
  | .grow => 115*S.u
  | .drain => 113*S.u-1800

theorem shrink_le (x : Face A) (e e' : Option E) : K.shrink x e e' ≤ 65*S.w := by
  unfold shrink
  have := K.hi x e
  omega

theorem shift (x : Face A) (e e' : Option E) :
    K.base x + K.fine e + 64*S.w = K.shrink x e e'+K.fine e' := by
  have := K.fine_top e'
  unfold shrink
  omega

theorem pre_shape (x : Cell A E) : Shape (K.pre x) (K.start x) S.u := by
  cases x with
  | grow => exact ground_shape _
  | drain => exact S.dFront_shape
  | normal x e e' =>
    have := K.top x
    rw [pre,start,field]
    apply ((long_shape.many _).append (ground_shape _)).cast
    all_goals unfold Scale.u; omega

theorem field_shape {a n : ℕ} (h : 7*a ≤ n) : Shape (field short n a) (n-a) n := by
  apply ((short_shape.many _).append (ground_shape _)).cast <;> omega

theorem field_clean {a n i : ℕ} (hi : 6*a ≤ i) (hu : i < n-a) :
    Paint (field short n a) i false := by
  have h : i-6*a < n-7*a := by omega
  exact ((ground_paint h).right (short_shape.many _)).cast (by omega)

theorem post_shape (x : Cell A E) : Shape (K.post x) (K.finish x) (114*S.u+64*S.w) := by
  cases x with
  | grow => exact S.gBack_shape
  | drain => exact S.dBack_shape
  | normal x e e' =>
    have := K.shrink_le x e e'
    apply field_shape
    unfold Scale.u; omega

theorem post_clean (x : Face A) (e e' : Option E) (i : ℕ)
    (hi : 6*K.shrink x e e' ≤ i)
    (hu : i < K.finish (.normal x e e')) :
    Paint (K.post (.normal x e e')) i false := by
  exact field_clean hi hu

/-- A control probe reads the signature in one of the two fields. -/
def bit (side : Bool) (j : ℕ) (x : Cell A E) :=
  signature (if side then K.post x else K.pre x) (j+1)

end Address

theorem ground_add (n m : ℕ) : ground (n+m) = ground n ++ ground m := by
  induction m with
  | zero => rw [show ground 0 = [] from rfl,append_nil,Nat.add_zero]
  | succ m ih =>
    rw [← Nat.add_assoc,show ground (n+m+1) = ground (n+m) ++ tile false from rfl,
      ih,append_assoc]
    rfl

theorem field_change {piece : List Bool} {a n i k : ℕ} (h : Shape piece k 7)
    (ha : 7*(a+3) ≤ n)
    (ht : signature (field piece n a) (i+1) ≠ signature (field piece n (a+3)) (i+1)) :
    28*a ≤ i ∧ i < 28*a+84 := by
  let z := n-7*(a+3)
  have he : n-7*a = 21+z := by unfold z; omega
  have hh := h.many a
  have hs := hh.append (ground_shape 21)
  have hg := hh.append (h.many 3)
  rw [field,field,he,copies_add,ground_add,← append_assoc] at ht
  by_cases hl : i < 28*a
  · rw [append_assoc,append_assoc (copies a piece) (copies 3 piece),
      sig_left _ _ (by rw [hh.count]; omega),sig_left _ _ (by rw [hh.count]; omega)] at ht
    contradiction
  by_cases hu : i < 28*a+84
  · omega
  · let j := i+1-(28*a+84)
    have hj : i+1 = 4*(a*7+21)+j := by unfold j; omega
    rw [hj,hs.skip,show 21 = 3*7 from rfl,hg.skip] at ht
    contradiction

end UTMs.Binary13

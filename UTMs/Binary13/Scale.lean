module

public import UTMs.Binary13.Device
public import Mathlib.Data.Fintype.EquivFin

/-!
# Dimensions of the binary packet layout

One block holds fourteen tape bits. There are 48w blocks per slot.
A program consumes 2r slots and emits 4(2r·48w + 64w) tokens.
Its command count is 64w(27r + 4). Both factors can be powers of two
with w and r/w arbitrarily large.
-/

@[expose] public section

namespace UTMs.Binary13

structure Scale where
  w : ℕ
  r : ℕ
  d : ℕ
  wide : 100000 ≤ w
  long : 300000*w < r
  power : 64*w*(27*r+4) = 2^d

namespace Scale

def u (S : Scale) := 48*S.w
def U (S : Scale) := 14*S.u
def L (S : Scale) := 2*S.r*S.U
def interior (S : Scale) := 2*S.r-115
def m (S : Scale) := 4*(2*S.r*S.u+64*S.w)

theorem large (S : Scale) : 1000 < S.r := by have := S.wide; have := S.long; omega
theorem pos (S : Scale) : 0 < S.r := by have := S.large; omega
theorem wideU (S : Scale) : 3 ≤ S.U := by unfold U u; have := S.wide; omega
theorem tokens (S : Scale) : 0 < S.m := by unfold m; have := S.wide; omega
theorem cost (S : Scale) : S.L + S.m = 2^S.d := by
  rw [← S.power]
  unfold L U m u
  ring

theorem residue (a : ℕ) : 2^(18*a+2) % 27 = 4 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 18*(a+1)+2 = (18*a+2)+18 by omega,Nat.pow_add,Nat.mul_mod,ih]

set_option maxHeartbeats 600000 in
theorem exists_wide (bound : ℕ) : ∃ S : Scale, bound ≤ S.w := by
  let z := Nat.clog 2 (100000+bound)
  let w := 2^z
  let k := 18*(z/18+3)+2
  let r := 2^k/27
  have hw : 100000+bound ≤ w := Nat.le_pow_clog (by decide) _
  have hr : 27*r + 4 = 2^k := by
    have := Nat.div_add_mod (2^k) 27
    rw [show 2^k % 27 = 4 from residue _] at this
    exact this
  have hk : z+24 ≤ k := by unfold k; omega
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  rw [Nat.pow_add,show 2^24 = 16777216 by decide,← hr] at hl
  have hs : 300000*w < r := by change w * 16777216 ≤ _ at hl; omega
  refine ⟨⟨w,r,6+z+k,by omega,hs,?_⟩,show bound ≤ w by omega⟩
  rw [hr,Nat.pow_add 2 (6+z) k,Nat.pow_add 2 6 z,show 2^6 = 64 by decide]

end Scale

structure Address (S : Scale) (A E : Type) where
  base : Face A → ℕ
  fine : Option E → ℕ
  blank : base .blank = 3600
  pad : base .pad = 3603
  neutral : fine none = 0
  lo : ∀ x, 3600 ≤ base x
  hi : ∀ x e, 4*(base x+fine e) ≤ S.w
  align : ∀ x e, (base x+fine e)%3 = 0
  unique : ∀ x e y f, base x+fine e = base y+fine f → x = y ∧ e = f

namespace Address

variable {S : Scale} {A E : Type}

theorem top (K : Address S A E) (x : Face A) : 4*K.base x ≤ S.w := by
  simpa only [K.neutral,Nat.add_zero] using K.hi x none

theorem fine_top (K : Address S A E) (e : Option E) : 4*K.fine e ≤ S.w := by
  have := K.hi .blank e
  omega

variable [Fintype A] [Fintype E]

noncomputable def rank : Face A → ℕ
  | .letter x => (Fintype.equivFin A x).val+1
  | _ => 0

def flag : Face A → ℕ
  | .pad => 3
  | _ => 0

noncomputable def index : Option E → ℕ
  | some e => (Fintype.equivFin E e).val+1
  | none => 0

theorem rank_le (x : Face A) : rank x ≤ Fintype.card A := by
  cases x with
  | letter x => exact (Fintype.equivFin A x).isLt
  | _ => exact Nat.zero_le _

theorem idx_lt (e : Option E) : index e < Fintype.card E+1 := by
  cases e with
  | some e => exact Nat.succ_lt_succ (Fintype.equivFin E e).isLt
  | none => exact Nat.zero_lt_succ _

theorem same (x y : Face A) (hr : rank x = rank y) (hf : flag x = flag y) : x = y := by
  cases x <;> cases y <;> simp [rank,flag] at hr hf ⊢
  exact (Fintype.equivFin A).injective (Fin.ext hr)

theorem same_index (x y : Option E) (h : index x = index y) : x = y := by
  cases x <;> cases y <;> simp [index] at h ⊢
  exact (Fintype.equivFin E).injective (Fin.ext h)

theorem exists_scale (A E : Type) [Fintype A] [Fintype E] :
    ∃ S : Scale, Nonempty (Address S A E) := by
  let a := Fintype.card A
  let e := Fintype.card E+1
  obtain ⟨S,hS⟩ := Scale.exists_wide (4*(3603+6*(e*a+e)))
  have hb (x : Face A) : flag x ≤ 3 := by cases x <;> simp [flag]
  refine ⟨S,⟨⟨fun x => 3600+6*(e*rank x)+flag x,fun f => 6*index f,
    by simp [rank,flag],by simp [rank,flag],rfl,?_,?_,?_,?_⟩⟩⟩
  · intro x; omega
  · intro x f
    have h₁ : e*rank x ≤ e*a := Nat.mul_le_mul_left _ (rank_le x)
    have h₂ : index f < e := idx_lt f
    have := hb x
    omega
  · intro x f; cases x <;> simp only [flag] <;> omega
  · intro x f y g he
    have h₁ : index f < e := idx_lt f
    have h₂ : index g < e := idx_lt g
    have := hb x
    have := hb y
    have hu : e*rank x + index f = e*rank y + index g := by omega
    have hv := congrArg (· % e) hu
    rw [Nat.mul_add_mod,Nat.mul_add_mod,Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] at hv
    have hw := congrArg (· / e) hu
    have he' : e > 0 := by omega
    rw [Nat.mul_add_div he',Nat.mul_add_div he',hv] at hw
    exact ⟨same x y (by omega) (by omega),same_index f g hv⟩

end Address

end UTMs.Binary13

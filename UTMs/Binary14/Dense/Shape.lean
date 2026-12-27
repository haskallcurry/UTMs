module

public import UTMs.Binary14.Dense.Code

/-!
# Choosing a power-of-two program length

The eight groups occupy a panel. Leave another n-1 positions after
it so all shifts fit, then pad each output strip to 8F logical bits.
One independent bound reserves space for the actual number of ones
in the seven printed strips. Both bounds concern just the program.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact

structure Shape where
  last : ℕ
  work : ℕ → ℕ
  ink : ℕ

namespace Shape

variable (S : Shape)

def n := S.last+1
def k := Nat.clog 2 S.n
def d := 2^S.k

def jobs (g : ℕ) := if g < 7 then S.work g else 0
def guard (g : ℕ) := S.n + S.jobs g
def width (g : ℕ) := slots S.k g*S.n + S.guard g
def panel := ((range 8).map S.width).sum

def exp := Nat.clog 2 (max S.d (max ((S.panel+S.last+7)/8) ((S.ink+S.d+9)/10)))
def f := 2^S.exp
def h := 2*S.f
def scale := 2+S.exp
def depth := 8+S.scale

def extra := 8*S.f-(S.panel+S.last)
def before := 302*S.f-S.panel
def early := S.d-S.ink
def late := 10*S.f-S.d-S.ink-S.early
def after := 10*S.f-2*S.d-S.late

theorem n_pos : 0 < S.n := Nat.succ_pos _
theorem f_pos : 0 < S.f := Nat.two_pow_pos _
theorem h_pos : 0 < S.h := Nat.mul_pos (by decide) S.f_pos
theorem address_fits : S.n ≤ S.d := Nat.le_pow_clog (by decide) _
theorem fits : S.d ≤ S.f ∧ S.panel+S.last ≤ 8*S.f ∧ S.ink+S.d ≤ 10*S.f := by
  have hh : max S.d (max ((S.panel+S.last+7)/8) ((S.ink+S.d+9)/10)) ≤ S.f :=
    Nat.le_pow_clog (by decide) _
  omega

theorem extra_ok : S.extra + (S.panel+S.last) = 8*S.f := Nat.sub_add_cancel S.fits.2.1

theorem before_ok : S.before + S.panel = 302*S.f :=
  Nat.sub_add_cancel (by have := S.fits; omega)

theorem before_gt : 117*S.h < S.before := by
  have := S.f_pos
  have := S.fits
  rw [h,before]
  omega

theorem early_le : S.d + S.early ≤ 4*S.f := by have := S.fits; rw [early]; omega

theorem late_eq : S.late+S.early+S.d+S.ink = 10*S.f := by
  have := S.fits
  rw [late,early]
  omega

theorem after_eq : S.late+S.after+2*S.d = 10*S.f := by
  have := S.fits
  rw [after,late,early]
  omega

theorem scale_eq : 2*S.h = 2^S.scale := by
  rw [scale,Nat.pow_add,h,f,← Nat.mul_assoc]

theorem depth_eq : 512*S.h = 2^S.depth := by
  rw [depth,Nat.pow_add,← S.scale_eq]
  omega

theorem guard_eq (g : ℕ) : S.guard g = 1+S.jobs g+S.last := by rw [guard,n]; omega

theorem width_pos (g : ℕ) : S.last < S.width g := by rw [width,guard,n]; omega

end Shape

end UTMs.Binary14.Dense

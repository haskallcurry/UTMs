module

public import UTMs.Binary14.Motion.Halt
public import UTMs.Binary14.Routes.Timing

/-!
# From packet operations to a bound on physical moves

A full packet prints fewer bits than there are commands in a period.
The exact timing formula therefore gives a quadratic bound in the
period times the sum of input packets and executed packets.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open List
open Compact (Rules)

namespace Stats

def Bounded (a : Stats) := a.twice ≤ a.size*a.size

theorem nil_bounded : Bounded nil := Nat.le_refl _

theorem Bounded.app {a b : Stats} (ha : Bounded a) (hb : Bounded b) : Bounded (a ++ b) := by
  have he : a.zeros*b.ones ≤ a.size*b.size := Nat.mul_le_mul (Nat.le_add_right _ _)
    (Nat.le_add_left _ _)
  rw [Bounded,app_size,app_twice]
  unfold Bounded at ha hb
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm b.size a.size,
    Nat.mul_assoc 2 a.zeros b.ones]
  omega

theorem bounded (w : Bits) : Bounded (ofBits w) := by
  induction w with
  | nil => exact nil_bounded
  | cons b w ih => exact Bounded.app (a := bit b) (Nat.zero_le _) ih

end Stats

variable {α : Type} (T : Rules α)

theorem cells_le : T.cells ≤ 2^T.depth := by
  rw [Rules.cells,← T.depth_eq]; omega

theorem printed_bound (c : Counter.Cfg α) (k : ℕ) :
    (printed T k c).size ≤ k*2^T.depth ∧ (printed T k c).Bounded := by
  induction k generalizing c with
  | zero => exact ⟨Nat.zero_le _,Stats.nil_bounded⟩
  | succ k ih =>
    rcases c with ⟨q,_ | ⟨x,xs⟩⟩
    · exact ⟨Nat.zero_le _,Stats.nil_bounded⟩
    · let c : Counter.Cfg α := ⟨q,x::xs⟩
      obtain ⟨hl,hb⟩ := ih ((T.tick c).getD c)
      refine ⟨?_,(Stats.bounded _).app hb⟩
      have hx : (Compact.physical (T.raw x)).length ≤ 2^T.depth := by
        rw [Compact.physical_length,T.raw_length,← T.depth_eq]
        have := Nat.mul_le_mul_right T.h (show (3+(T.move x).code)*39 ≤ 195 by
          have := (T.move x).bound; omega)
        omega
      change (Stats.ofBits (Compact.physical (T.raw x)) ++ printed T k ((T.tick c).getD c)).size ≤ _
      rw [Stats.app_size,Stats.ofBits_size,Nat.succ_mul]
      omega

theorem duration_bound {P n z R : ℕ} {a : Stats}
    (hp : P ≤ R) (hn : n+a.size ≤ R) (hz : z ≤ n) (hr : 1 ≤ R) (ha : a.Bounded) :
    duration P 0 n z a ≤ 75 * R^2 := by
  have ho : a.ones ≤ a.size := Nat.le_add_left _ _
  have he : n+a.size+a.ones ≤ 2*R := by omega
  have h₁ := Nat.mul_le_mul he
    (show 4*(P+0)+7+2*(n+a.size+a.ones) ≤ 8*R+7 by omega)
  have h₂ := Nat.mul_le_mul (show a.ones ≤ R by omega)
    (show 2*(0+2+n)+8+a.ones ≤ 3*R+12 by omega)
  have h₃ := Nat.mul_le_mul hn (show 2*(0+2)+2+(n+a.size) ≤ R+6 by omega)
  have h₄ : a.twice ≤ R*R := ha.trans (Nat.mul_le_mul (show a.size ≤ R by omega) (by omega))
  have h₅ : R ≤ R*R := by simpa using Nat.mul_le_mul_left R hr
  unfold duration cost
  dsimp only
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_comm R (8*R),Nat.mul_comm R (3*R),
    Nat.mul_comm R 7,Nat.mul_comm R 12,
    Nat.mul_comm R 6,pow_two] at h₁ h₂ h₃ ⊢
  omega

theorem input_bound (T : Rules α) (c : Counter.Cfg α) (hq : c.pos = 0) (k : ℕ) :
    duration (2^T.depth) 0 (T.payload c).length ((T.payload c).count false) (printed T k c) ≤
      75*((c.data.length+k+1)*2^T.depth)^2 := by
  have hp := Nat.two_pow_pos T.depth
  obtain ⟨hl,hb⟩ := printed_bound T c k
  apply duration_bound _ _ count_le_length _ hb
  · rw [Nat.succ_mul]; omega
  · rw [T.payload_length,hq,Nat.zero_mul,Nat.add_zero,Nat.succ_mul,Nat.add_mul]
    have := Nat.mul_le_mul_left c.data.length (cells_le T)
    rw [Nat.mul_comm T.cells]
    omega
  · rw [Nat.succ_mul]; omega

variable {T} [Nonempty α]

theorem steps_bound {c : Counter.Cfg α} (hq : c.pos = 0) {k : ℕ}
    (h : runFor T.tick k c = some ⟨3,[]⟩) :
    ∃ n, (∃ z, runFor step n (Binary.input .L (T.input 0 c)) = some z ∧ step z = none) ∧
      n ≤ 75*((c.data.length+k+1)*2^T.depth)^2 := by
  refine ⟨_,exact_steps (q := 3) (by omega) h 0,?_⟩
  exact input_bound T c hq k

end UTMs.Binary14.Motion

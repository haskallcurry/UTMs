module

public import UTMs.Binary14.Boundary.Sweep

/-!
# Exact timing differences for all twelve new tables

The common cost omits the neutral pairs added during execution.
A completed sweep traverses all preceding neutral pairs twice and
the newest ones once on the way back. The last sweep never returns.
-/

@[expose] public section

namespace UTMs.Binary14.Boundary

open List State StateTransition Watch

def cost (p : Mode) : ℕ → Cycle → ℕ
  | 0, _ => 0
  | n+1, x => price p x + (sweep x).elim 0 (cost p n)

theorem timed (p : Mode) {m : ℕ} {x z : Cycle} {y : Config × ℕ} (h : Rep p x y)
    (hr : runFor sweep m x = some z) :
    ∃ w, Rep p z w ∧ Path p (cost p m x) y w := by
  induction m generalizing x y with
  | zero => cases hr; exact ⟨_,h,.refl⟩
  | succ m ih =>
    rw [runFor] at hr
    obtain ⟨v,hv,he⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨w,hw,hk⟩ := piece p h hv
    obtain ⟨q,hq,hl⟩ := ih hw he
    rw [cost,hv]
    exact ⟨_,hq,hk.trans hl⟩

/-- Starting after i sweeps, with m successful sweeps and one last
empty deletion remaining. The count a includes both kinds of
double-zero crossings. -/
def formula (p : Mode) (i m n a : ℕ) :=
  n + 2*((2*m+1)*i + (m+1)*m)*rise p +
    (m+1)*turnDelay p + haltDelay p + 2*extra p*a

theorem last {x : Cycle} (u xs : Bits) (g i : ℕ) (h : sweep (.live u g xs i) = some x) :
    (ending u xs = true ∧ x = .done (g+2) (i+1) ∧ crosses u xs = 0) ∨
    (ending u xs = false ∧ ∃ q ys, x = .live (update u).1 q ys (i+1)) := by
  cases xs with
  | nil =>
    cases he : (update u).2 <;> simp [sweep,he] at h <;> cases h <;>
      simp [ending,crosses,he]
  | cons b ys =>
    cases he : (update u).2 <;> simp [sweep,he] at h <;> cases h <;> simp [ending]

theorem cost_formula {m : ℕ} {u xs : Bits} {g i f j : ℕ} (hu : u ≠ [])
    (hr : runFor sweep (m+1) (.live u g xs i) = some (.done f j)) :
    ∃ n a, 10*(m+1) ≤ n ∧ a ≤ 2*m ∧ j = i+(m+1) ∧
      ∀ p : Mode, cost p (m+1) (.live u g xs i) = formula p i m n a := by
  induction m generalizing u xs g i with
  | zero =>
    rw [runFor] at hr
    obtain ⟨z,hz,hk⟩ := Option.bind_eq_some_iff.mp hr
    cases hk
    rcases last u xs g i hz with ⟨he,hz',hc⟩ | ⟨_,q,ys,hy⟩
    · cases hz'
      refine ⟨_,0,(basic_le hu g xs).1,by decide,rfl,?_⟩
      intro p
      simp [cost,hz,price,he,hc,formula]
      grind
    · cases hy
  | succ m ih =>
    rw [runFor] at hr
    obtain ⟨z,hz,hk⟩ := Option.bind_eq_some_iff.mp hr
    rcases last u xs g i hz with ⟨_,rfl,_⟩ | ⟨he,q,ys,rfl⟩
    · rw [runFor] at hk; contradiction
    have hn : (update u).1 ≠ [] := by simpa [← length_pos_iff,(scanned u).2] using hu
    obtain ⟨n,a,hn',ha,hj,ht⟩ := ih hn hk
    have := basic_le hu g xs
    refine ⟨basic u g xs+n,crosses u xs+a,by omega,by omega,by omega,?_⟩
    intro p
    rw [cost,hz,Option.elim_some,ht,price,he]
    simp only [Bool.false_eq_true,↓reduceIte,formula]
    grind

def delay (p : Mode) (e a : ℕ) :=
  2*e*(e-1)*(rise p-1) + e*turnDelay p + haltDelay p + 2*extra p*a

theorem delay_ok (p : Mode) (m n a : ℕ) :
    1+formula p 0 m n a = 1+formula none 0 m n a + delay p (m+1) a := by
  have hr : 1 ≤ rise p := by
    have check : ∀ q : Mode, 1 ≤ rise q := by decide
    exact check p
  simp only [delay,formula,Nat.add_sub_cancel,
    show rise none = 1 from rfl,show extra none = 0 from rfl,
    show turnDelay none = 0 from rfl,show haltDelay none = 0 from rfl]
  have h : rise p = 1 + (rise p-1) := by omega
  grind

theorem delay_le (p : Mode) {m n a : ℕ} (hn : 10*(m+1) ≤ n) (ha : a ≤ 2*m) :
    delay p (m+1) a ≤ 1+formula none 0 m n a := by
  have hp : turnDelay p + 4*extra p ≤ 10 ∧ haltDelay p ≤ 2 ∧ rise p ≤ 2 ∧
      turnDelay p + haltDelay p ≤ 10 := by
    have check : ∀ q : Mode, turnDelay q + 4*extra q ≤ 10 ∧ haltDelay q ≤ 2 ∧
        rise q ≤ 2 ∧ turnDelay q + haltDelay q ≤ 10 := by decide
    exact check p
  have h₁ := Nat.mul_le_mul_left m hp.1
  have h₂ := Nat.mul_le_mul_left (2*extra p) ha
  have h₃ := Nat.mul_le_mul_left (2*(m+1)*m) (show rise p-1 ≤ 1 by omega)
  simp only [delay,formula,Nat.add_sub_cancel,show rise none = 1 from rfl,
    show extra none = 0 from rfl,show turnDelay none = 0 from rfl,show haltDelay none = 0 from rfl]
  grind

end UTMs.Binary14.Boundary

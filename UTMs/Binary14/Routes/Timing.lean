module

public import UTMs.Binary14.Routes.Universal
public import UTMs.Binary14.Motion.Run

/-!
# Exact timing differences on arbitrary inputs

Count the F1, F01 and F010 returns of the original machine. Internal
detours of the alternative routes are never counted as new returns.
Three integers then give all twelve halt times.
-/

@[expose] public section

namespace UTMs.Binary14.Route

open State StateTransition

/-- Only external entries into F are counted. The extra moves in
the RM route depend on the bit immediately following 01. -/
def delay (p : Route) (a b z : ℕ) : ℕ :=
  match p with
  | .ll _ | .lf _ => 0
  | .rl .viaC => 2 * (a + b)
  | .rl _ | .lm _ => 2 * b
  | .rm _ => 2 * (b + z)

def single (x : Config) : ℕ :=
  if x.state = F ∧ x.tape.read = true then 1 else 0

def double (x : Config) : ℕ :=
  if x.state = F ∧ x.tape.read = false ∧ x.tape.right.headD false = true then 1 else 0

def followed (x : Config) : ℕ := if x.tape.right.tail.headD false then 0 else double x

abbrev base : Route := .ll .viaC

theorem cost_bound (x : Config) :
    followed x ≤ double x ∧ 2 * single x + 4 * double x ≤ base.cost x := by
  by_cases hf : x.state = F
  · cases h : x.tape.read <;> cases hr : x.tape.right.headD false <;>
      cases ht : x.tape.right.tail.headD false <;>
      simp only [cost,single,double,followed,hf,h,hr,ht] <;> simp [onOne,onPair]
  · simp [cost,single,double,followed,hf]

theorem cost_eq (p : Route) (x : Config) (a b z : ℕ) :
    p.cost x + p.delay a b z =
      base.cost x + p.delay (single x + a) (double x + b) (followed x + z) := by
  by_cases hf : x.state = F
  · cases h : x.tape.read <;> cases hr : x.tape.right.headD false <;>
      cases ht : x.tape.right.tail.headD false <;>
      simp only [cost,single,double,followed,hf,h,hr,ht] <;> simp [onOne,onPair]
    all_goals cases p <;> rename_i r <;> cases r <;> simp [delay] <;> omega
  · simp [cost,single,double,followed,hf]

def Finishes (p : Route) (x : Config) (n : ℕ) :=
  ∃ z, runFor p.tm.step n x = some z ∧ p.tm.step z = none

theorem times {x u : Config} {k : ℕ} (hr : runFor core k x = some u) (hh : core u = none) :
    ∃ n a b z, z ≤ b ∧ 2*a + 4*b ≤ n ∧ ∀ p y, Aligned p x y → Finishes p y (n + p.delay a b z) := by
  induction k generalizing x with
  | zero =>
    cases hr
    refine ⟨0,0,0,0,by decide,by decide,?_⟩
    intro p y h
    have he : p.delay 0 0 0 = 0 := by
      cases p <;> rename_i r <;> cases r <;> rfl
    rw [he]
    exact ⟨y,rfl,(stop h hh).1⟩
  | succ k ih =>
    rw [runFor] at hr
    obtain ⟨v,hv,hu⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨n,a,b,z,hz,hb,ht⟩ := ih hu
    obtain ⟨h₁,h₂⟩ := cost_bound x
    refine ⟨base.cost x + n,single x+a,double x+b,followed x+z,by omega,by omega,?_⟩
    intro p y h
    obtain ⟨w,hw,he⟩ := advance h hv 0
    obtain ⟨d,hd,hs⟩ := ht p w hw
    refine ⟨d,?_,hs⟩
    have hm : base.cost x+n + p.delay (single x+a) (double x+b) (followed x+z) =
        p.cost x + (n+p.delay a b z) := by
      have := cost_eq p x a b z
      omega
    rw [hm,runFor_add,plain he,Option.bind_some,hd]

theorem unique {p : Route} {x : Config} {n m : ℕ}
    (hn : p.Finishes x n) (hm : p.Finishes x m) : n = m := by
  suffices ∀ {i j}, p.Finishes x i → p.Finishes x j → i ≤ j by
    exact Nat.le_antisymm (this hn hm) (this hm hn)
  rintro i j ⟨a,ha,_⟩ ⟨b,hb,hb'⟩
  by_contra! h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  rw [hk,Nat.succ_add,← Nat.add_succ,runFor_add,hb,Option.bind_some,runFor,hb'] at ha
  cases ha

/-- Five routes have equal times on every input. For the other seven
the slowdown is determined by the three common return counts. -/
theorem halt_times (t : Tape Bool) (n : ℕ)
    (hn : ∃ z, runFor step n ⟨L,t⟩ = some z ∧ step z = none) :
    ∃ a b z, z ≤ b ∧ 2*a + 4*b ≤ n ∧ ∀ p : Route, p.Finishes ⟨L,t⟩ (n + p.delay a b z) := by
  have hb : base.Finishes ⟨L,t⟩ n := by rw [Finishes,base,original]; exact hn
  obtain ⟨d,hd,hh⟩ := id hb
  obtain ⟨u,_,hu⟩ := tr_eval_rev (respects base) (init base t)
    (mem_eval.mpr ⟨reaches_of_runFor hd,hh⟩)
  obtain ⟨hr,hs⟩ := mem_eval.mp hu
  obtain ⟨k,hk⟩ := runFor_of_reaches hr
  obtain ⟨m,a,b,z,hz,hb',ht⟩ := times hk hs
  have he : n = m := unique hb (ht base _ (init base t))
  subst m
  exact ⟨a,b,z,hz,hb',fun p => ht p _ (init p t)⟩

end UTMs.Binary14.Route

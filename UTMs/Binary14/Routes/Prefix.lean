module

public import UTMs.Binary14.Routes.Monitor
public import UTMs.Binary14.Routes.Timing

/-!
# A time bound for every observation

A partial return through F contains no D0 event. Complete returns
cost at most twice as many transitions on any of the other routes.
The same factor therefore bounds the time to any specified D0.
-/

@[expose] public section

namespace UTMs.Binary14

namespace Watch

variable {f : Config → Option Config} {n i d : ℕ} {x z : Config}

theorem reached_by (h : runFor (logged f) n (x,i) = some (z,i+d)) :
    ∃ k y, k ≤ n ∧ y ∈ monitor f d x ∧ runFor f k x = some y := by
  induction n generalizing x i d with
  | zero =>
    simp [runFor] at h
    rw [h.2]
    exact ⟨0,x,le_rfl,Part.mem_some _,rfl⟩
  | succ n ih =>
    cases d with
    | zero => exact ⟨0,x,Nat.zero_le _,Part.mem_some _,rfl⟩
    | succ d =>
      rw [runFor,logged] at h
      cases hs : f x with
      | none => rw [hs] at h; cases h
      | some a =>
        rw [hs] at h
        by_cases he : Event x
        · rw [ite_eq_left he,show i+(d+1) = i+1+d by omega] at h
          obtain ⟨k,y,hk,hm,hy⟩ := ih (x := a) (i := i+1) (d := d) h
          refine ⟨k+1,y,by omega,?_,?_⟩
          · rwa [at_event hs he]
          · rw [runFor,hs,Option.bind_some,hy]
        · rw [ite_eq_right he] at h
          obtain ⟨k,y,hk,hm,hy⟩ := ih (x := a) (i := i) (d := d+1) h
          refine ⟨k+1,y,by omega,?_,?_⟩
          · rwa [(between hs he _).resolve_right (Nat.succ_ne_zero d)]
          · rw [runFor,hs,Option.bind_some,hy]

end Watch

namespace Route

open State Watch

theorem at_most_twice (p : Route) (x : Config) : p.cost x ≤ 2*base.cost x := by
  obtain ⟨hz,hb⟩ := cost_bound x
  have he := cost_eq p x 0 0 0
  unfold base at *
  cases p <;> rename_i a <;> cases a <;> simp only [delay] at he <;> omega

variable {p : Route} {x y z u : Config} {n i j : ℕ}

theorem prefix_run (hy : base.Aligned x y) (hz : p.Aligned x z)
    (hr : runFor (logged base.tm.step) n (y,i) = some (u,j)) :
    ∃ m v, m ≤ 2*n ∧ runFor (logged p.tm.step) m (z,i) = some (v,j) := by
  induction n using Nat.strong_induction_on generalizing x y z i with
  | ind n ih =>
    by_cases hij : i = j
    · subst j
      exact ⟨0,z,Nat.zero_le _,rfl⟩
    have hn : n ≠ 0 := by rintro rfl; cases hr; contradiction
    cases hx : core x with
    | none =>
      have he := (stop hy hx).1
      cases n with
      | zero => contradiction
      | succ n => rw [runFor,logged,he] at hr; cases hr
    | some a =>
      obtain ⟨b,hb,hb'⟩ := advance hy hx i
      rcases le_or_gt (base.cost x) n with hl|hl
      · obtain ⟨c,hc,hc'⟩ := advance hz hx i
        obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hl
        rw [runFor_add,hb',Option.bind_some] at hr
        have := positive base x
        obtain ⟨m,v,hm,hv⟩ := ih d (by omega) hb hc hr
        have := at_most_twice p x
        refine ⟨p.cost x + m,v,by omega,?_⟩
        rw [runFor_add,hc',Option.bind_some,hv]
      · have he : ¬Event x := by
          intro h
          have : base.cost x = 1 := by simp [cost,h.1]
          omega
        obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hl.le
        rw [ite_eq_right he,hd,runFor_add,hr,Option.bind_some] at hb'
        exact (hij (Nat.le_antisymm (no_event hr).1 (no_event hb').1)).elim

theorem monitor_time (p : Route) (t : Tape Bool) (hr : runFor (logged step) n (⟨L,t⟩,0) =
    some (u,j)) :
    ∃ m v, m ≤ 2*n ∧ v ∈ monitor p.tm.step j ⟨L,t⟩ ∧ runFor p.tm.step m ⟨L,t⟩ = some v := by
  have hs : runFor (logged base.tm.step) n (⟨L,t⟩,0) = some (u,j) := by
    rw [base,original]; exact hr
  obtain ⟨k,w,hk,hw⟩ := prefix_run (init base t) (init p t) hs
  rw [← Nat.zero_add j] at hw
  obtain ⟨m,v,hm,hv,he⟩ := reached_by hw
  exact ⟨m,v,hm.trans hk,hv,he⟩

end Route

end UTMs.Binary14

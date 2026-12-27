module

public import UTMs.Binary14.Boundary.Timing
public import UTMs.Binary14.Boundary.Compare
public import UTMs.Binary14.Routes.Timing

/-!
# Comparing physical halt times on a common input

A single D0 count determines every time difference for a machine
halting on one. One additional count handles both machines halting farther right. The
bound of twice the original time applies to all twenty-four tables.
-/

@[expose] public section

namespace UTMs.Binary14.Boundary

open List State StateTransition Watch
open Compact.Padding (More one)

def Finishes (T : Binary.Machine State) (w : Bits) (n : ℕ) :=
  ∃ z, runFor T.step n (Binary.input L w) = some z ∧ T.step z = none

theorem Finishes.pad {T : Binary.Machine State} {u w : Bits} {n : ℕ} (h : Finishes T u n)
    (he : More (Binary.input L u) (Binary.input L w)) : Finishes T w n := by
  obtain ⟨z,hz,hh⟩ := h
  obtain ⟨i,hi⟩ := he
  obtain ⟨j,hj⟩ := Motion.extra_moves T (Binary.input L u) n i
  obtain ⟨_,he⟩ := one T z j
  rw [hz] at hj
  rw [hh] at he
  rw [Finishes,hi]
  exact ⟨_,hj,he⟩

theorem exact_steps (p : Mode) {m : ℕ} {u xs : Bits} {g f j : ℕ} (hu : u ≠ [])
    (hv : Valid xs) (hr : runFor sweep m (.live u g xs 0) = some (.done f j)) :
    Finishes (tm p) (layout u g xs) (1+cost p m (.live u g xs 0)) ∧
      tally (tm p).step (Binary.input L (layout u g xs)) = Part.some j := by
  have hs : Path p 1 (Binary.input L (layout u g xs),0)
      (beginAt p 0 u (queue (g+1) xs),0) := by
    obtain ⟨_,_,rfl⟩ := exists_cons_of_ne_nil hu
    rw [beginAt, strip, Nat.zero_mul, replicate_zero, nil_append]
    rfl
  obtain ⟨w,hw,hk⟩ := timed p (Rep.live hu hv) hr
  cases hw with
  | @done z _ hz =>
    have hh := hs.trans hk
    refine ⟨⟨z,erase_log hh,hz⟩,?_⟩
    have hc : (z,j) ∈ eval (logged (tm p).step) (Binary.input L (layout u g xs),0) :=
      mem_eval.mpr ⟨reaches_of_runFor hh,by simp [logged,hz]⟩
    rw [tally,Part.eq_some_iff.mpr hc]; rfl

theorem differences {w : Bits} {n : ℕ} (hw : Input w) (h : Finishes machine w n) :
    ∃ e a, 0 < e ∧ a ≤ 2*(e-1) ∧ tally machine.step (Binary.input L w) = Part.some e ∧
      ∀ p : Mode, delay p e a ≤ n ∧ Finishes (tm p) w (n+delay p e a) := by
  obtain ⟨u,xs,g,hu,hv,he⟩ := hw
  obtain ⟨z,hz,hs⟩ := h
  have hh : Halts machine.step (Binary.input L (layout u g xs)) :=
    (tr_eval_dom (Compact.Padding.respects machine) he).mp
      (UTMs.halts_iff.mpr ⟨z,reaches_of_runFor hz,hs⟩)
  have hc : (eval sweep (.live u g xs 0)).Dom := by
    have hlog := (tally_dom _ _).mpr hh
    rw [← original] at hlog
    exact (congrArg (fun x : Part (ℕ × ℕ) => x.Dom) (measurements none hu hv g)).mp hlog
  obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp hc
  obtain ⟨hr,hd⟩ := mem_eval.mp hy
  obtain ⟨m,hm⟩ := runFor_of_reaches hr
  cases y with
  | live v k ys j =>
    cases ys <;> cases hb : (update v).2 <;> simp [sweep,hb] at hd
  | done f j =>
    cases m with
    | zero => cases hm
    | succ m =>
      obtain ⟨b,a,hb,ha,hj,ht⟩ := cost_formula hu hm
      have ha' (p : Mode) := exact_steps p hu hv hm
      simp only [ht] at ha'
      have h₀ := ha' none
      rw [original] at h₀
      have hn : n = 1+formula none 0 m b a := by
        apply Route.unique (p := .ll .viaC) (x := Binary.input L w)
        · rw [Route.Finishes,Route.original]; exact ⟨z,hz,hs⟩
        · rw [Route.Finishes,Route.original]; exact h₀.1.pad he
      rw [Nat.zero_add] at hj
      subst j
      refine ⟨m+1,a,by omega,ha,(Compact.Padding.same_count _ he).trans h₀.2,?_⟩
      intro p
      rw [hn,← delay_ok]
      exact ⟨delay_le p hb ha,(ha' p).1.pad he⟩

theorem bound (p : Choice) {w : Bits} {n : ℕ} (hw : Input w) (h : Finishes machine w n) :
    ∃ m, n ≤ m ∧ m ≤ 2*n ∧ Finishes (select p) w m := by
  cases p with
  | inl r =>
    obtain ⟨a,b,z,hz,hb,ht⟩ := Route.halt_times (Tape.atRight false [] w) n h
    refine ⟨n+r.delay a b z,by omega,?_,ht r⟩
    cases r <;> rename_i s <;> cases s <;> simp [Route.delay] <;> omega
  | inr e =>
    obtain ⟨_,_,_,_,_,ht⟩ := differences hw h
    obtain ⟨hb,he⟩ := ht (some e)
    exact ⟨_,Nat.le_add_right _ _,by omega,he⟩

end UTMs.Binary14.Boundary

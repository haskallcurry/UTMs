module

public import UTMs.Binary14.Boundary.Queue
public import UTMs.Binary14.Observe.Tally

/-!
# An exact sweep model on arbitrary nonempty program memories

The model records only the original number of memory bits. It needs no
assumption about the period or the first command on the empty queue.
-/

@[expose] public section

namespace UTMs.Binary14.Boundary

open List State StateTransition Grill13

def extend (w : Bits × Bool) (x : Bool) :=
  (w.1 ++ [w.2 ^^ x], w.2 ^^ x)

def update (u : Bits) := u.foldl extend ([], false)

theorem scanned (u : Bits) :
    Scan u (update u).1 (update u).2 ∧ (update u).1.length = u.length := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨.nil, rfl⟩
  | append_singleton u x ih =>
    rw [update, foldl_append, ← update]
    have h := ih.1.snoc ((update u).2 ^^ x)
    rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor] at h
    exact ⟨h,by simp [extend,ih.2]⟩

/-- A live gap is stored one below its physical length. The terminal
record contains the measured length, including the overwritten marker. -/
inductive Cycle
  | live (u : Bits) (g : ℕ) (xs : Bits) (i : ℕ)
  | done (length events : ℕ)

def sweep : Cycle → Option Cycle
  | .done _ _ => none
  | .live u g xs i =>
    let w := update u
    if w.2 then match xs with
      | [] => some (.done (g+2) (i+1))
      | _ :: ys => some (.live w.1 (g+1) ys (i+1))
    else some (.live w.1 g (add xs) (i+1))

def layout (u : Bits) (g : ℕ) (xs : Bits) :=
  pairs u ++ false :: queue (g+1) xs

inductive Rep (p : Mode) : Cycle → Config × ℕ → Prop
  | live {u xs : Bits} {g i : ℕ} (hu : u ≠ []) (hv : Valid xs) :
    Rep p (.live u g xs i) (beginAt p i u (queue (g+1) xs), i)
  | done {x : Config} {i : ℕ} (hx : (tm p).step x = none) :
    Rep p (.done (read p x.tape) i) (x,i)

variable (p : Mode)

theorem start {u xs : Bits} (hu : u ≠ []) (hv : Valid xs) (g : ℕ) :
    ∃ z, Rep p (.live u g xs 0) z ∧
      Reaches (logStep p) (Binary.input L (layout u g xs),0) z := by
  refine ⟨_, .live hu hv, ?_⟩
  obtain ⟨_, _, rfl⟩ := exists_cons_of_ne_nil hu
  rw [beginAt, strip, Nat.zero_mul, replicate_zero, nil_append]
  exact .single rfl

theorem returnRun {u v : Bits} {b : Bool} (h : Scan u v b) (hu : u ≠ [])
    (i g : ℕ) (xs : Bits) :
    Path p (2*(i*rise p+u.length)+1+(2+2*extra p)*(!b).toNat)
      (back L (deck p i v) (queue (g+1) xs),i)
      (beginAt p i v (queue (g+1) xs),i) := by
  rw [queue_succ]
  have hr := rewind p i (scan_zeros h (i*rise p)) (by simp [hu]) (margin p i) (queue g xs)
  rw [length_append, length_replicate] at hr
  exact hr

/-- Cost common to all machines, excluding the neutral pairs. -/
def basic (u : Bits) (g : ℕ) (xs : Bits) :=
  6 + 2*u.length +
    if (update u).2 then match xs with
      | [] => g+3
      | b :: _ => 2*(g+1)+3+2*(!b).toNat+2*u.length+1
    else pushTime none g xs + 2*u.length+3

def ending (u xs : Bits) := (update u).2 && xs.isEmpty

def crosses (u xs : Bits) := if (update u).2 then 0 else 1+atZero xs

def price (p : Mode) : Cycle → ℕ
  | .done _ _ => 0
  | .live u g xs i =>
    basic u g xs + turnDelay p + 2*extra p*crosses u xs +
      if ending u xs then 2*(i*rise p)+haltDelay p else 2*((2*i+1)*rise p)

theorem basic_le {u : Bits} (hu : u ≠ []) (g : ℕ) (xs : Bits) :
    10 ≤ basic u g xs ∧ crosses u xs ≤ 2 := by
  have hn := length_pos_iff.mpr hu
  cases xs with
  | nil => cases h : (update u).2 <;> simp [basic,crosses,h,pushTime,atZero] <;> omega
  | cons b xs =>
    cases b <;> cases h : (update u).2 <;> simp [basic,crosses,h,pushTime,atZero] <;> omega

theorem piece {x x' : Cycle} {y : Config × ℕ} (he : Rep p x y) (hs : sweep x = some x') :
    ∃ z, Rep p x' z ∧ Path p (price p x) y z := by
  cases he with
  | done hx => cases hs
  | @live u xs g i hu hv =>
    have h := scanned u
    have hn : (update u).1 ≠ [] := by simpa [← length_pos_iff,h.2] using hu
    have e := commandRun p i h.1 hu i (queue (g+1) xs)
    have r := returnRun p h.1 hu (i+1)
    cases hb : (update u).2
    · simp only [sweep,hb,Bool.false_eq_true,↓reduceIte,Option.some.injEq] at hs
      subst x'
      rw [hb] at e r
      have hr := (e.trans (pushRun p i hv g _)).trans (r g _)
      refine ⟨_, .live hn (valid_add hv), ?_⟩
      convert hr using 1
      simp [price, basic, crosses, ending, hb, pushTime, show extra none = 0 from rfl]
      grind
    · rw [hb] at e r
      cases xs with
      | nil =>
        simp only [sweep,hb,↓reduceIte,Option.some.injEq] at hs
        subst x'
        have hr := e.trans (emptyRun p i (g+1) _)
        have hstop := Rep.done (i := i+1) (done p
          (replicate (g+1) true ++ deck p (i+1) (update u).1))
        unfold deck at hstop
        rw [read_end] at hstop
        refine ⟨_,hstop,?_⟩
        convert hr using 1
        · simp [price,basic,crosses,ending,hb]; omega
        · rfl
      | cons b ys =>
        simp only [sweep,hb,↓reduceIte,Option.some.injEq] at hs
        subst x'
        have hr := (e.trans (popRun p i hv (g+1) _)).trans (r (g+1) _)
        refine ⟨_, .live hn hv.tail, ?_⟩
        convert hr using 1
        simp [price,basic,crosses,ending,hb]
        grind

theorem respects : Respects sweep (logStep p) (Rep p) := by
  intro x y he
  cases hs : sweep x with
  | none =>
    cases he with
    | done hx => simp [logStep,Watch.logged,hx]
    | @live u xs _ _ _ _ =>
      cases xs <;> cases hb : (update u).2 <;> simp [sweep,hb] at hs
  | some z =>
    obtain ⟨w,hw,hr⟩ := piece p he hs
    refine ⟨w,hw,hr.strict ?_⟩
    cases he with
    | done => contradiction
    | @live u xs g i hu hv =>
      have := basic_le hu g xs
      rw [price]
      omega

def measures : Cycle → ℕ × ℕ
  | .live _ _ _ _ => (0,0)
  | .done g i => (g,i)

def observed (p : Mode) (y : Config × ℕ) := (read p y.1.tape, y.2)

theorem at_stop {x : Cycle} {y : Config × ℕ} (h : Rep p x y) (hs : sweep x = none) :
    observed p y = measures x := by
  cases h with
  | done => rfl
  | @live u xs _ _ _ _ =>
    cases xs <;> cases hb : (update u).2 <;> simp [sweep,hb] at hs

theorem measurements {u xs : Bits} (hu : u ≠ []) (hv : Valid xs) (g : ℕ) :
    (eval (logStep p) (Binary.input L (layout u g xs),0)).map (observed p) =
      (eval sweep (.live u g xs 0)).map measures := by
  obtain ⟨z,hz,hr⟩ := start p hu hv g
  rw [reaches_eval hr]
  apply Part.ext
  intro n
  rw [Part.mem_map_iff,Part.mem_map_iff]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨w,he,hw⟩ := tr_eval_rev (respects p) hz hv
    exact ⟨w,hw,(at_stop p he (mem_eval.mp hw).2).symm⟩
  · rintro ⟨w,hw,rfl⟩
    obtain ⟨v,he,hv⟩ := tr_eval (respects p) hz hw
    exact ⟨v,hv,at_stop p he (mem_eval.mp hw).2⟩

end UTMs.Binary14.Boundary

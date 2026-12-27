module

public import UTMs.Binary14.Machine

/-!
# Counting occurrences of D reading zero

Pausing just before D0 and then taking one table step gives the next
observation. Counting these events is independent of the program and
of the number of transitions spent sweeping back and forth.
-/

@[expose] public section

namespace UTMs.Binary14.Watch

open State StateTransition

def Event (x : Config) : Prop := x.state = D ∧ x.tape.read = false

instance (x : Config) : Decidable (Event x) := inferInstanceAs (Decidable (_ ∧ _))

def logged (f : Config → Option Config) (p : Config × ℕ) : Option (Config × ℕ) :=
  (f p.1).map (fun c => (c, if Event p.1 then p.2+1 else p.2))

theorem erase_log {f : Config → Option Config} {x y : Config} {n i j : ℕ}
    (h : runFor (logged f) n (x,i) = some (y,j)) : runFor f n x = some y := by
  induction n generalizing x i with
  | zero => cases h; rfl
  | succ n ih =>
    rw [runFor,logged] at h
    rw [runFor]
    cases he : f x with
    | none => rw [he] at h; cases h
    | some a =>
      rw [he] at h
      exact ih (x := a) h

/-- Pause at D0. The ordinary halt C0 still ends a run. -/
def pause (f : Config → Option Config) (x : Config) : Option Config :=
  if x.state = D ∧ x.tape.read = false then none else f x

/-- The state just after the next D0, undefined if there is no such step. -/
def nextFor (f : Config → Option Config) (s : Config) : Part Config :=
  (eval (pause f) s).bind fun x => Part.ofOption (f x)

def monitor (f : Config → Option Config) : ℕ → Config → Part Config
  | 0, s => Part.some s
  | n+1, s => (nextFor f s).bind (monitor f n)

abbrev quiet := pause step
abbrev next := nextFor step
abbrev watch := monitor step

theorem watch_succ (n : ℕ) (s : Config) :
    watch (n+1) s = (next s).bind (watch n) := rfl

variable {a b c : Config} {m n : ℕ}

theorem to_step (h : b ∈ quiet a) : b ∈ step a := by
  rw [quiet, pause] at h
  split at h
  · cases h
  · exact h

theorem plain (h : Reaches quiet a b) : Reaches step a b :=
  Relation.ReflTransGen.mono (fun x y => to_step (a := x) (b := y)) a b h

theorem plain₁ (h : Reaches₁ quiet a b) : Reaches₁ step a b :=
  Relation.TransGen.mono (fun x y => to_step (a := x) (b := y)) a b h

theorem next_mem (h : b ∈ next a) :
    ∃ x, Reaches quiet a x ∧ quiet x = none ∧ step x = some b := by
  obtain ⟨x, hx, hb⟩ := Part.mem_bind_iff.mp h
  exact ⟨x, (mem_eval.mp hx).1, (mem_eval.mp hx).2, Part.mem_ofOption.mp hb⟩

theorem watch_zero (h : b ∈ watch 0 a) : b = a := Part.mem_some_iff.mp h

theorem watch_add (m n : ℕ) (s : Config) :
    watch (m+n) s = (watch m s).bind (watch n) := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add]; exact (Part.bind_some s (watch n)).symm
  | succ m ih =>
    rw [Nat.succ_add, watch_succ, watch_succ, Part.bind_assoc]
    exact congrArg (Part.bind (next s)) (funext ih)

theorem advance (h : Reaches quiet a b) (hn : 0 < n) :
    watch n a = watch n b := by
  cases n with
  | zero => omega
  | succ k => simp only [watch_succ, next, nextFor, reaches_eval h]

theorem reaches (h : b ∈ watch n a) : Reaches step a b := by
  induction n generalizing a with
  | zero => rw [watch_zero h]; exact .refl
  | succ n ih =>
    obtain ⟨x, hx, hu⟩ := Part.mem_bind_iff.mp h
    obtain ⟨_, hy, _, he⟩ := next_mem hx
    exact (plain hy).trans (.head he (ih hu))

theorem reaches₁ (hn : 0 < n) (h : b ∈ watch n a) : Reaches₁ step a b := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨x, hx, hu⟩ := Part.mem_bind_iff.mp h
    obtain ⟨_, hy, _, he⟩ := next_mem hx
    exact Relation.TransGen.trans_right (plain hy) (.trans_left (.single he) (reaches hu))

/-- The last event of the segment leaves the head just before the word r.
The remaining steps to b are free of D0 events. -/
def Span (n : ℕ) (a b : Config) (r : List Bool) : Prop :=
  0 < n ∧ ∃ x ∈ watch n a, x.tape.right = r ∧ Reaches quiet x b

namespace Span

variable {u v : List Bool}

theorem single (hq : quiet a = none) (hs : step a = some b)
    (hu : b.tape.right = u) (hr : Reaches quiet b c) : Span 1 a c u := by
  have hn : b ∈ next a := Part.mem_bind_iff.mpr
    ⟨a, mem_eval.mpr ⟨.refl, hq⟩, Part.mem_ofOption.mpr hs⟩
  exact ⟨by decide, b, Part.mem_bind_iff.mpr ⟨b, hn, Part.mem_some _⟩, hu, hr⟩

theorem of_prefix (hr : Reaches quiet a b) (h : Span n b c u) : Span n a c u := by
  rw [Span, advance hr h.1]
  exact h

theorem head (ha : quiet a = some b) (h : Span n b c u) : Span n a c u :=
  of_prefix (.single ha) h

theorem finish (h : Span n a b u) (hr : Reaches quiet b c) : Span n a c u := by
  obtain ⟨hn, x, hx, hu, hh⟩ := h
  exact ⟨hn, x, hx, hu, hh.trans hr⟩

theorem tail (h : Span n a b u) (hb : quiet b = some c) : Span n a c u :=
  h.finish (.single hb)

theorem trans (h : Span m a b u) (k : Span n b c v) : Span (m+n) a c v := by
  obtain ⟨hm, x, hx, _, hr⟩ := h
  obtain ⟨hn, y, hy, hv, hh⟩ := k
  refine ⟨by omega, y, ?_, hv, hh⟩
  rw [watch_add]
  exact Part.mem_bind_iff.mpr ⟨_, hx, by rw [advance hr hn]; exact hy⟩

theorem forget (h : Span n a b u) : Reaches₁ step a b := by
  obtain ⟨hn, x, hx, _, hr⟩ := h
  exact (reaches₁ hn hx).trans_left (plain hr)

end Span

end UTMs.Binary14.Watch

module

public import UTMs.Binary14.Compact.Packet
public import UTMs.Binary14.Observe.Total

/-!
# One packet on the physical tape

The clock records the length of the initial gap plus the cells already
consumed, excluding the two guard ones. Every complete packet consumes
312h physical cells and runs 512h commands.
-/

@[expose] public section

namespace UTMs.Binary14.Compact.Frame

open List StateTransition
open Result (gap empty_run)
open Watch (Total)

variable {α : Type} {T : Rules α} (P : Frame T)

def cells := 312*P.h

def layout (t g : ℕ) (u : Bits) := running P.depth t g P.program (physical u)

def Timed (g : ℕ) (c : Counter.Cfg α) (s : Config) : Prop :=
  c.pos < 4 ∧ ∃ u v t, P.Packed c.data u ∧ v.length = c.pos*P.unitSize ∧
    s = P.layout t g (u ++ v)

variable {P} {g : ℕ} {c d : Counter.Cfg α} {s : Config}

theorem Timed.span_one (h : P.Timed g c s) (hs : T.tick c = some d) :
    ∃ s', P.Timed (g+P.cells) d s' ∧ Watch.Span (2^P.depth) s s' (Result.suffix s') := by
  rcases c with ⟨q, xs⟩
  obtain ⟨hq, u, v, t, hu, hv, rfl⟩ := h
  change P.Packed xs u at hu
  cases hu with
  | nil => cases hs
  | @cons x xs p rest hp hrest =>
    cases hs
    obtain ⟨w, e, hw, he, hout⟩ := P.output x hq hv
    have hu : (physical p).length = P.cells := by
      rw [physical_length, hp.1, period, cells]; omega
    have hne : physical p ≠ [] :=
      length_pos_iff.mp (by rw [hu]; exact Nat.mul_pos (by decide) P.h_pos)
    have hlen : (P.program ++ []).length = 2^P.depth := by rw [append_nil, P.program_length x]
    have hvalid := physical_valid (p ++ (rest ++ v))
    rw [physical_append] at hvalid
    have hr := (P.read hp).chunk.run_span [] (physical (rest ++ v)) hlen hvalid t g hne
    rw [append_nil, nil_append, hu, ← physical_append (rest ++ v), append_assoc rest, hout,
      ← append_assoc rest, P.program_length x] at hr
    rw [append_assoc p]
    refine ⟨P.layout (t+2^P.depth) (g+P.cells) (rest ++ w ++ e),
      ⟨advance_lt _ _, _, _, _, hrest.append hw, he, rfl⟩, ?_⟩
    simpa only [layout, running, Result.suffix, back, Tape.atLeft, Result.suffix_queue,
      physical_append, append_assoc] using! hr

theorem Timed.span_many {k : ℕ} (h : P.Timed g c s) (hk : 0 < k)
    (hr : runFor T.tick k c = some d) :
    ∃ s', P.Timed (g+k*P.cells) d s' ∧
      Watch.Span (k*2^P.depth) s s' (Result.suffix s') := by
  induction k generalizing g c s with
  | zero => omega
  | succ k ih =>
    rw [runFor] at hr
    obtain ⟨u, hu, hv⟩ := Option.bind_eq_some_iff.mp hr
    obtain ⟨s', h', hs⟩ := h.span_one hu
    by_cases hz : k = 0
    · subst k; cases hv; rw [Nat.one_mul, Nat.one_mul]; exact ⟨s', h', hs⟩
    obtain ⟨s'', h'', ht⟩ := ih h' (by omega) hv
    rw [Nat.succ_mul, Nat.add_comm (k*P.cells), ← Nat.add_assoc, Nat.succ_mul,
      Nat.add_comm (k*2^P.depth)]
    exact ⟨s'', h'', hs.trans ht⟩

theorem Timed.advance_many {k : ℕ} (h : P.Timed g c s) (hr : runFor T.tick k c = some d) :
    ∃ s', P.Timed (g+k*P.cells) d s' ∧ Reaches step s s' := by
  by_cases hk : k = 0
  · subst k; rw [Nat.zero_mul, Nat.add_zero]; cases hr; exact ⟨s, h, .refl⟩
  obtain ⟨s', h', hs⟩ := h.span_many (by omega) hr
  exact ⟨_, h', hs.forget.to_reflTransGen⟩

theorem failed {p : Bits} {n : ℕ} (hp : (true :: p).length = 2^n) (t g : ℕ) :
    Total step 1 (running n t g (true :: p) []) := by
  have he := (next_command_quiet n t true p (queue (g+2) []) hp).to_reflTransGen
  change (Watch.watch 1 _).Dom ∧ Watch.watch 2 _ = Part.none
  rw [running, Watch.advance he (by decide), Watch.advance he (by decide)]
  exact ⟨Watch.final_pop _ _, Watch.last_pop _ _⟩

theorem drain {w : Bits} {p : Bits} {n : ℕ} (hp : (idle w.length ++ true :: p).length = 2^n)
    (t g : ℕ) :
    let s := running n t g (idle w.length ++ true :: p) (physical w)
    (∃ y ∈ eval step s, gap y.tape = g + 2*w.length + 3) ∧
      Total step (2*w.length+1) s := by
  dsimp only
  by_cases hn : w = []
  · subst w; exact ⟨empty_run (d := n) hp t g, failed (n := n) hp t g⟩
  have he : physical w ≠ [] := length_pos_iff.mp
    (by rw [physical_length]; have := length_pos_iff.mpr hn; omega)
  have hv := physical_valid w
  have h := (skip w).chunk.run_span (true :: p) [] hp (by rw [append_nil]; exact hv) t g he
  rw [append_nil, nil_append, physical_length, show (idle w.length).length = 2*w.length
    by rw [idle, length_replicate]] at h
  have hl : (true :: (p ++ idle w.length)).length = 2^n := by
    change ((true :: p) ++ idle w.length).length = 2^n
    rwa [length_append, Nat.add_comm, ← length_append]
  rw [reaches_eval h.forget.to_reflTransGen]
  exact ⟨empty_run hl _ _, h.total (by decide) (failed hl _ _)⟩

variable [Nonempty α]

theorem Timed.last {q : ℕ} (h : P.Timed g ⟨q, []⟩ s) :
    (∃ y ∈ eval step s, gap y.tape = g + q*(2*P.unitSize) + 3) ∧
      Total step (q*(2*P.unitSize)+1) s := by
  obtain ⟨hq, _, v, t, hu, hv, rfl⟩ := h
  change q < 4 at hq
  change v.length = q*P.unitSize at hv
  change P.Packed [] _ at hu
  cases hu
  have hlt : v.length < P.before := by
    rw [hv, unitSize, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right P.h (by omega)) P.before_gt
  obtain ⟨p, hp⟩ : ∃ p, P.program = idle v.length ++ true :: p := by
    have hh : idle P.before = idle v.length ++ true :: replicate (2*P.before-2*v.length-1) true := by
      unfold idle
      rw [← replicate_succ, replicate_append_replicate]
      exact congrArg (fun n => replicate n true) (by omega)
    rw [program, hh, append_assoc, append_assoc, cons_append]
    exact ⟨_, rfl⟩
  obtain ⟨x⟩ := ‹Nonempty α›
  have hl := P.program_length x
  rw [layout, nil_append]
  rw [hp] at hl
  have he := drain hl t g
  dsimp only at he
  rw [← hp, hv, Nat.mul_left_comm 2] at he
  exact he

theorem Timed.finish {q : ℕ} (h : P.Timed g ⟨q, []⟩ s) :
    ∃ y ∈ eval step s, gap y.tape = g + q*(2*P.unitSize) + 3 := h.last.1

def Represents (P : Frame T) (c : Counter.Cfg α) (s : Config) : Prop :=
  ∃ g, P.Timed g c s

theorem simulates (P : Frame T) : Simulates T.tick machine.step P.Represents where
  step := by
    rintro c s c' ⟨g, h⟩ hc
    obtain ⟨s', h', r⟩ := h.span_one hc
    exact ⟨_, ⟨_, h'⟩, r.forget⟩
  stop := by
    rintro ⟨q, xs⟩ s ⟨g, h⟩ hc
    cases xs with
    | nil =>
      obtain ⟨_, hy, _⟩ := h.finish
      exact hy.choose
    | cons => cases hc

theorem Timed.halts_iff (h : P.Timed g c s) :
    Halts machine.step s ↔ Halts T.tick c := P.simulates.halts_iff ⟨g, h⟩

end UTMs.Binary14.Compact.Frame

namespace UTMs.Binary14.Compact.Rules

open List StateTransition
open Result (gap)
open Watch (Total)

variable {α : Type} (T : Rules α)

def cells := 312*T.h

def layout (t g : ℕ) (u : Bits) := running T.depth t g T.program (physical u)

def Timed (g : ℕ) (c : Counter.Cfg α) (s : Config) : Prop :=
  c.pos < 4 ∧ ∃ u v t, T.Packed c.data u ∧ v.length = c.pos*T.unitSize ∧
    s = T.layout t g (u ++ v)

variable {T} {g : ℕ} {c d : Counter.Cfg α} {s : Config}

theorem Timed.span_one (h : T.Timed g c s) (hs : T.tick c = some d) :
    ∃ s', T.Timed (g+T.cells) d s' ∧ Watch.Span (2^T.depth) s s' (Result.suffix s') :=
  Frame.Timed.span_one (P := T.frame) h hs

theorem Timed.span_many {k : ℕ} (h : T.Timed g c s) (hk : 0 < k)
    (hr : runFor T.tick k c = some d) :
    ∃ s', T.Timed (g+k*T.cells) d s' ∧
      Watch.Span (k*2^T.depth) s s' (Result.suffix s') :=
  Frame.Timed.span_many (P := T.frame) h hk hr

theorem Timed.advance_many {k : ℕ} (h : T.Timed g c s) (hr : runFor T.tick k c = some d) :
    ∃ s', T.Timed (g+k*T.cells) d s' ∧ Reaches step s s' :=
  Frame.Timed.advance_many (P := T.frame) h hr

variable [Nonempty α]

theorem Timed.last {q : ℕ} (h : T.Timed g ⟨q, []⟩ s) :
    (∃ y ∈ eval step s, gap y.tape = g + q*(2*T.unitSize) + 3) ∧
      Total step (q*(2*T.unitSize)+1) s :=
  Frame.Timed.last (P := T.frame) h

theorem Timed.finish {q : ℕ} (h : T.Timed g ⟨q, []⟩ s) :
    ∃ y ∈ eval step s, gap y.tape = g + q*(2*T.unitSize) + 3 :=
  Frame.Timed.finish (P := T.frame) h

def Represents (T : Rules α) (c : Counter.Cfg α) (s : Config) : Prop :=
  ∃ g, T.Timed g c s

theorem simulates (T : Rules α) : Simulates T.tick machine.step T.Represents :=
  T.frame.simulates

theorem Timed.halts_iff (h : T.Timed g c s) :
    Halts machine.step s ↔ Halts T.tick c :=
  Frame.Timed.halts_iff (P := T.frame) h

end UTMs.Binary14.Compact.Rules

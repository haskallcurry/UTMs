module

public import UTMs.Binary14.Poly.Cursor

/-!
# Bounded runs with an exact final count

When the source is still running at the limit the runner predicts a
D0 count at the next source checkpoint. When the source stops, only
the last countdown remains to be added.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open StateTransition

variable {Q : Type} (M : Binary.Machine Q)

def follow : ℕ → Cursor Q → Cursor Q
  | 0, r => r
  | n+1, r =>
    match M.fetch r.source with
    | none => r
    | some a => follow n (r.advance a)

def cursor (c : Binary.Config Q) (fuel : ℕ) := follow M fuel (begin c)

inductive Outcome where
  | running (nextEvents : ℕ)
  | halts (steps : ℕ) (r : Report)
  deriving Repr, DecidableEq

variable [DecidableEq Q] (c : Binary.Config Q)

theorem follow_valid (fuel : ℕ) (r : Cursor Q) (h : r.Valid M c) :
    let v := follow M fuel r
    v.Valid M c ∧ v.steps ≤ r.steps + fuel ∧
      (v.steps = r.steps + fuel ∨ M.fetch v.source = none) := by
  induction fuel generalizing r with
  | zero => exact ⟨h,le_rfl,.inl rfl⟩
  | succ n ih =>
    rw [follow]
    cases ha : M.fetch r.source with
    | none => exact ⟨h,Nat.le_add_right _ _,.inr ha⟩
    | some a =>
      have he := ih _ (h.next ha).1
      rwa [show (r.advance a).steps + n = r.steps+(n+1) by
        change r.steps+1+n = _; omega] at he

theorem cursor_valid (fuel : ℕ) :
    let v := cursor M c fuel
    v.Valid M c ∧ v.steps ≤ fuel ∧ (v.steps = fuel ∨ M.fetch v.source = none) := by
  have he := follow_valid M c fuel (begin c) (Cursor.load_valid _ _)
  rw [show (begin c).steps = 0 from rfl,Nat.zero_add] at he
  exact he

theorem packet_event {α : Type} [Nonempty α] {T : Compact.Rules α} {x y : Counter.Cfg α}
    (hq : x.pos < 4) {k : ℕ} (hn : 0 < k) (hp : runFor T.tick k x = some y) :
    ∃ z, z ∈ Watch.watch (k * 2^T.depth) (Binary.input .L (T.input 0 x)) := by
  obtain ⟨_,_,_,z,hz,_⟩ := (T.timed 0 x hq).span_many hn hp
  rw [T.first_event 0 x (Nat.mul_pos hn (Nat.two_pow_pos T.depth))]
  exact ⟨z,hz⟩

theorem checkpoint {r : Cursor Q} (h : r.Valid M c) (hn : 0 < r.packets) :
    ∃ z, z ∈ Watch.watch (r.packets * period M) (start M c) := by
  obtain ⟨w,_,_,hp⟩ := h.packet
  have hq : (initial M c).pos < 4 := Nat.zero_lt_succ _
  rw [period,start,inputWord]
  exact packet_event (T := (target M).rules) hq hn hp

def run (fuel : ℕ) :=
  let v := cursor M c fuel
  match M.fetch v.source with
  | none => Outcome.halts v.steps (report M v.finalCount none)
  | some a => Outcome.running ((v.advance a).packets * period M)

def Correct (fuel : ℕ) : Outcome → Prop
  | .halts t r => t ≤ fuel ∧
    (∃ d, runFor M.step t c = some d ∧ M.step d = none ∧ d.tape.read = r.bit) ∧
    Accurate M c r
  | .running n => (∃ d, runFor M.step (fuel+1) c = some d) ∧
    0 < n ∧ ∃ z, z ∈ Watch.watch n (start M c)

theorem run_correct (fuel : ℕ) : Correct M c fuel (run M c fuel) := by
  let v := cursor M c fuel
  obtain ⟨h,hf,hs⟩ := cursor_valid M c fuel
  change v.Valid M c at h
  change v.steps = fuel ∨ M.fetch v.source = none at hs
  unfold run
  dsimp only
  cases ha : M.fetch v.source with
  | none =>
    have hd : M.step v.source = none := by rw [Binary.Machine.step,ha]; rfl
    have hh := accurate M c (h.halt hd) none (by intro _ hn; cases hn)
    refine ⟨hf,⟨v.source,h.source,hd,?_⟩,hh⟩
    have he := hh.2.2.2.2.1
    have hm : v.source ∈ eval M.step c := mem_eval.mpr ⟨reaches_of_runFor h.source,hd⟩
    rw [Part.eq_some_iff.mpr hm,Part.map_some] at he
    exact Part.some_injective he
  | some a =>
    have ht := hs.resolve_right (by rw [ha]; exact Option.some_ne_none _)
    obtain ⟨hn,hp⟩ := h.next ha
    have hpos : 0 < (v.advance a).packets := by omega
    refine ⟨⟨(v.advance a).source,?_⟩,Nat.mul_pos hpos (Nat.two_pow_pos _),checkpoint M c hn hpos⟩
    rw [← ht]
    exact hn.source

end UTMs.Binary14.Poly

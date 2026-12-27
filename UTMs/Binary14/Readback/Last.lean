module

public import UTMs.Binary14.Readback.Inspect
public import UTMs.Binary14.Readback.Output

/-!
# Running the recorder with a finite source-step limit

The packet runner keeps the most recent checkpoint. If the queue
drains before the next checkpoint, return the saved configuration.
One look ahead distinguishes a halt at the limit from a longer run.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

def recordFrom : ℕ → Queue (Token Q) → Option (Binary.Config Q)
  | fuel, q =>
    match decode q.flat.data with
    | none => none
    | some (d,j) =>
      match Queue.skip (target M).rules j q with
      | none => some d
      | some v =>
        match fuel with
        | 0 => none
        | fuel+1 => recordFrom fuel v

def Recorded (c : Binary.Config Q) (fuel : ℕ) : Option (Binary.Config Q) → Prop
  | none => ∃ d, runFor M.step (fuel+1) c = some d
  | some d => ∃ t ≤ fuel, runFor M.step t c = some d ∧ M.step d = none

theorem recordFrom_correct (fuel : ℕ) {c : Binary.Config Q} {w : List Value} {b : Bool}
    (hw : Stores c w) {q : Queue (Token Q)} (hq : q.flat = config M c w b) :
    Recorded M c fuel (recordFrom M fuel q) := by
  induction fuel generalizing c w b q
  all_goals
    rw [recordFrom,hq,read_config M hw]
    dsimp only
    have hh := Queue.skip_eq (target M).rules (jump M c w.length b) q
    rw [hq] at hh
    cases he : M.step c with
    | none =>
      rw [counted_end M he] at hh
      have hs := Option.map_eq_none_iff.mp hh.symm
      rw [hs]
      exact ⟨0,Nat.zero_le _,rfl,he⟩
    | some d =>
      obtain ⟨v,hv,hlen,hk⟩ := counted_one M hw he b
      rw [hk] at hh
      obtain ⟨r,hr,hf⟩ := Option.map_eq_some_iff.mp hh.symm
      rw [hr]
      first
      | exact ⟨d,by rw [runFor,he]; rfl⟩
      | rename_i n ih
        have h := ih hv hf
        dsimp only
        cases hh' : recordFrom M n r with
        | none =>
          rw [hh'] at h
          obtain ⟨x,hx⟩ := h
          exact ⟨x,by rw [runFor,he,Option.bind_some,hx]⟩
        | some x =>
          rw [hh'] at h
          obtain ⟨t,ht,hr',hx⟩ := h
          exact ⟨t+1,by omega,by rw [runFor,he,Option.bind_some,hr'],hx⟩

variable (c : Binary.Config Q)

def record (fuel : ℕ) :=
  let v := initial M c
  recordFrom M fuel ⟨v.pos,v.data,[]⟩

theorem record_correct (fuel : ℕ) : Recorded M c fuel (record M c fuel) :=
  recordFrom_correct M fuel (b := false) (q := ⟨(initial M c).pos,(initial M c).data,[]⟩)
    (load_stores c) (by simp [Queue.flat,initial])

theorem record_eq (p : Route) {fuel : ℕ} {d : Binary.Config Q} (h : record M c fuel = some d) :
    output M p (inputWord M c) = Part.some d := by
  have he := record_correct M c fuel
  rw [h] at he
  obtain ⟨_,_,hr,hd⟩ := he
  exact saved M p c hr hd

end UTMs.Binary14.Poly

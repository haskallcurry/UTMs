module

public import UTMs.Binary14.Readback.Time

/-!
# Executing observations on the packet queue

The queue observer gets the distance to the next checkpoint exclusively
from the current packets. The fast observer predicts the same point by
executing the source instead. Both are total on every finite request.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

namespace Queue

variable {α : Type} (T : Compact.Rules α)

def skip : ℕ → Queue α → Option (Queue α)
  | 0, q => some q
  | k+1, q =>
    match q.take with
    | none => none
    | some (x,xs,ys) => skip k (put T q.pos x xs ys)

theorem skip_eq (k : ℕ) (q : Queue α) :
    runFor T.tick k q.flat = (skip T k q).map flat := by
  induction k generalizing q with
  | zero => rfl
  | succ k ih =>
    rw [runFor,skip]
    cases h : q.take with
    | none => rw [empty _ h]; rfl
    | some v =>
      rcases v with ⟨x,xs,ys⟩
      rw [one T q h,Option.bind_some]
      exact ih _

end Queue

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

def readFrom : ℕ → ℕ → Queue (Token Q) → Option (Point Q)
  | t, k, q =>
    match decode q.flat.data with
    | none => none
    | some h =>
      match t with
      | 0 => some (k,h)
      | t+1 =>
        match Queue.skip (target M).rules h.2 q with
        | none => none
        | some s => readFrom t (k+h.2) s

def inspect (t : ℕ) :=
  let v := initial M c
  readFrom M t 0 ⟨v.pos,v.data,[]⟩

omit [DecidableEq Q] in
def predict (t : ℕ) : Option (Point Q) :=
  let v := cursor M c t
  if v.steps = t then some (v.packets,v.source,jump M v.source v.records v.phase) else none

variable (p : Route)

theorem observe_none {k : ℕ} (h : observe M p (inputWord M c) k = Part.none) (t : ℕ) :
    observe M p (inputWord M c) (k+t) = Part.none := by
  induction t with
  | zero => exact h
  | succ t ih => rw [← Nat.add_assoc,observe,ih,Part.bind_none]

theorem readFrom_correct (t : ℕ) {i k : ℕ} {q : Queue (Token Q)}
    (hi : observe M p (inputWord M c) i = sample M p (inputWord M c) k)
    (hr : runFor (target M).rules.tick k (initial M c) = some q.flat) :
    Part.ofOption (readFrom M t k q) = observe M p (inputWord M c) (i+t) := by
  induction t generalizing i k q with
  | zero =>
    rw [Nat.add_zero,hi,sample,inputWord,Compact.Rules.measure_ok p
      (show (initial M c).pos < 4 from Nat.zero_lt_succ _) hr,Part.bind_some,readFrom]
    cases decode q.flat.data <;> rfl
  | succ t ih =>
    have hh := hi
    rw [sample,inputWord,Compact.Rules.measure_ok p
      (show (initial M c).pos < 4 from Nat.zero_lt_succ _) hr,Part.bind_some] at hh
    rw [readFrom]
    cases h : decode q.flat.data with
    | none =>
      rw [h] at hh
      exact (observe_none M c p hh (t+1)).symm
    | some f =>
      rw [h] at hh
      change observe M p (inputWord M c) i = Part.some (k,f) at hh
      have hs : observe M p (inputWord M c) (i+1) = sample M p (inputWord M c) (k+f.2) := by
        rw [observe,hh]
        exact Part.bind_some _ _
      have ht : runFor (target M).rules.tick (k+f.2) (initial M c) =
          (Queue.skip (target M).rules f.2 q).map Queue.flat := by
        rw [runFor_add,hr,Option.bind_some,Queue.skip_eq]
      rw [show i+(t+1) = i+1+t by omega]
      dsimp only
      cases he : Queue.skip (target M).rules f.2 q with
      | none =>
        rw [he] at ht
        rw [sample_none M p c ht] at hs
        exact (observe_none M c p hs t).symm
      | some r =>
        rw [he] at ht
        exact ih (q := r) hs ht

theorem inspect_correct (t : ℕ) :
    Part.ofOption (inspect M c t) = observe M p (inputWord M c) t := by
  have hh := readFrom_correct M c p t (i := 0) (k := 0)
    (q := ⟨(initial M c).pos,(initial M c).data,[]⟩) rfl (by simp [runFor,Queue.flat])
  rw [Nat.zero_add] at hh
  exact hh

theorem predict_correct (t : ℕ) :
    Part.ofOption (predict M c t) = observe M p (inputWord M c) t := by
  let v := cursor M c t
  obtain ⟨h,hl,hs⟩ := cursor_valid M c t
  have hv : Visible M p c v := visible M p c t
  change v.steps ≤ t at hl
  unfold predict
  dsimp only
  rcases hl.eq_or_lt with he|he
  · rw [ite_eq_left he]
    rw [Visible,he] at hv
    exact hv.symm
  · rw [ite_eq_right he.ne]
    have hh : M.step v.source = none := by
      rw [Binary.Machine.step,hs.resolve_left he.ne]; rfl
    exact (past M p c hv h hh he).symm

end UTMs.Binary14.Poly

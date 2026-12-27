module

public import UTMs.FourFive.Halt
public import UTMs.Binary14.Runs

/-!
# The binary stream represented by the gate

A low zero stands for 1, and a low one for 01. When the gate is open,
the 1 of a pair remains to be consumed. A deletion leaves the gate open
exactly on a zero. The following k appends then print k low zeros.
-/

@[expose] public section

namespace UTMs.FourFive

open List StateTransition Grill13
open Binary14 (unit copies cmds)

def stream (b : Bool) (w : Bits) : Bits :=
  (if b then [true] else []) ++ w.flatMap unit

theorem stream_append (b : Bool) (w u : Bits) :
    stream b (w ++ u) = stream b w ++ u.flatMap unit := by
  rw [stream, stream, flatMap_append, append_assoc]

theorem stream_nil {b : Bool} {w : Bits} (h : stream b w = []) : b = false ∧ w = [] := by
  cases b <;> cases w with
  | nil => simp_all [stream]
  | cons x xs => cases x <;> cases h

theorem delete {g : ℕ} {a b : Bool} {xs w : Bits} (h : stream a w = b :: xs) :
    ∃ n v, Trip State.C (line g a w) (line n (!b) v) ∧
      stream (!b) v = xs ∧ span g w = span n v := by
  cases a with
  | true =>
    change true :: w.flatMap unit = b :: xs at h
    cases h
    exact ⟨_, _, close _ _, rfl, rfl⟩
  | false =>
    cases w with
    | nil => cases h
    | cons x w =>
      cases x
      · change true :: w.flatMap unit = b :: xs at h
        cases h
        exact ⟨_,_, pop _ _ _, rfl, by simp only [span, length_cons]; omega⟩
      · change false :: true :: w.flatMap unit = b :: xs at h
        cases h
        exact ⟨_,_, pop _ _ _, rfl, by simp only [span, length_cons]; omega⟩

theorem push_many {d k g : ℕ} {p w : Bits} {a : Bool}
    (h : (replicate k false ++ p).length = 2^d)
    (ok : cut (encode d (replicate k false ++ p)) ≠ none)
    (hs : 0 < k → a = true → w ≠ []) :
    Reaches step (rest d (replicate k false ++ p) g a w)
      (rest d (p ++ replicate k false) g a (w ++ replicate k (!a))) := by
  induction k generalizing w p with
  | zero => simp only [replicate_zero, nil_append, append_nil]; exact .refl
  | succ k ih =>
    rw [replicate_succ, cons_append] at h ok ⊢
    obtain ⟨hc,hr⟩ := Trip.execute (b := false) (push g a w (hs (by omega))) h ok
    rw [append_assoc] at hc hr
    have hh := ih (p := p ++ [false]) (w := w ++ [!a]) (by
      simp only [length_append, length_cons, length_nil, length_replicate] at h ⊢
      omega) hc (by simp)
    rw [append_assoc, singleton_append, append_assoc, singleton_append, ← replicate_succ] at hh
    exact hr.to_reflTransGen.trans hh

/-- At the start of a run the trailing deletion has been moved to the front.
The span counts the gap, the gate, and all cells still held in the queue. -/
def Ready (d : ℕ) (program : Bits) (n : ℕ) (queue : Bits) (c : Config) : Prop :=
  ∃ p g a w, program = p ++ [true] ∧ stream a w = queue ∧
    span g w = n ∧ c = rest d (true :: p) g a w

theorem single_run {d k n : ℕ} {b : Bool} {xs u : Bits} {c : Config}
    (hp : (cmds k ++ u).length = 2^d) (hq : Ready d (cmds k ++ u) n (b :: xs) c)
    (hs : 0 < k → 2 ≤ xs.length) :
    ∃ c', Ready d (u ++ cmds k) (n+k) (xs ++ copies k (unit b)) c' ∧ Reaches₁ step c c' := by
  obtain ⟨p,g,a,w,he,hw,rfl,rfl⟩ := hq
  obtain ⟨j,v,ht,hv,hn⟩ := delete (g := g) hw
  have hl : (true :: p).length = 2^d := by rw [he] at hp; simpa using hp
  obtain ⟨hcut,hr⟩ := Trip.execute (b := true) ht hl (can_read hl)
  have he' : p ++ [true] = replicate k false ++ (true :: u) := by
    rw [← he, cmds, append_assoc, singleton_append]
  rw [he'] at hcut hr
  have hk : 0 < k → (!b) = true → v ≠ [] := by
    rintro h _ rfl
    have hh := hs h
    rw [← hv] at hh
    cases b <;> simp [stream] at hh
  have ha := push_many (g := j) (by rwa [← he', ← he]) hcut hk
  refine ⟨_, ⟨u ++ replicate k false, j, !b, v ++ replicate k (!(!b)), ?_, ?_, ?_, rfl⟩,
    hr.trans_left ha⟩
  · rw [cmds, append_assoc]
  · rw [stream_append, hv, Bool.not_not, flatMap_replicate]; rfl
  · rw [hn, span, span, length_append, length_replicate, ← Nat.add_assoc]

end UTMs.FourFive

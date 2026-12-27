module

public import UTMs.Binary14.Result.OneBlock

/-!
# Reading the other side of a source machine

Reflect the source before applying the output compiler. The numerical
output now starts at the old head and goes left. This lets a second
copy of the fourteen-state machine serve as the fixed source, since its
own output lies to the left of the head.
-/

@[expose] public section

namespace UTMs.Binary14.Fixed

open StateTransition
open Binary (number)
open Result

variable {Q : Type}

def reflect (c : Binary.Config Q) : Binary.Config Q :=
  ⟨c.state, c.tape.right, c.tape.read, c.tape.left⟩

def turn : Dir → Dir | .left => .right | .right => .left

def mirror (M : Binary.Machine Q) : Binary.Machine Q where
  states := M.states
  covers := M.covers
  table q b := (M.table q b).map (fun a => ⟨a.write, turn a.move, a.next⟩)

theorem reflect_step (M : Binary.Machine Q) (c : Binary.Config Q) :
    (mirror M).step (reflect c) = (M.step c).map reflect := by
  simp only [Binary.Machine.step, Binary.Machine.fetch, mirror, reflect]
  cases M.table c.state c.tape.read with
  | none => rfl
  | some a => rcases a with ⟨w, d, q⟩; cases d <;> rfl

theorem reflect_run (M : Binary.Machine Q) (n : ℕ) (c : Binary.Config Q) :
    runFor (mirror M).step n (reflect c) = (runFor M.step n c).map reflect := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [runFor, runFor, reflect_step]
    cases M.step c with
    | none => rfl
    | some d => exact ih d

theorem reflect_eval (M : Binary.Machine Q) (c : Binary.Config Q) :
    eval (mirror M).step (reflect c) = (eval M.step c).map reflect := by
  have hs : Respects M.step (mirror M).step (fun c d => d = reflect c) := by
    rintro a _ rfl
    cases ha : M.step a with
    | none => rw [reflect_step, ha]; rfl
    | some b => exact ⟨_, rfl, .single (by rw [reflect_step, ha]; rfl)⟩
  apply Part.ext
  intro d
  rw [Part.mem_map_iff]
  constructor
  · intro hd
    obtain ⟨e, he, hu⟩ := tr_eval_rev hs (a₁ := c) rfl hd
    exact ⟨e, hu, he.symm⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨d, rfl, hd⟩ := tr_eval hs rfl he
    exact hd

/-- Each step can add at most one significant bit on the left. -/
theorem left_bound {M : Binary.Machine Q} {c d : Binary.Config Q} {n : ℕ}
    (h : runFor M.step n c = some d) {k : ℕ} (hk : number c.tape.left < 2^k) :
    number d.tape.left < 2^(k+n) := by
  induction n generalizing c k with
  | zero => cases h; exact hk
  | succ n ih =>
    rw [runFor] at h
    obtain ⟨a, ha, hr⟩ := Option.bind_eq_some_iff.mp h
    rw [show k+n.succ = k+1+n by omega]
    apply ih hr
    obtain ⟨⟨w, dir, q⟩, _, rfl⟩ := Option.map_eq_some_iff.mp ha
    rw [Nat.pow_succ]
    have := Bool.toNat_le w
    cases dir with
    | left =>
      change number c.tape.left.tail < _
      cases he : c.tape.left with
      | nil => exact Nat.mul_pos (Nat.two_pow_pos _) (by decide)
      | cons x xs =>
        rw [he, number] at hk
        rw [List.tail_cons]
        omega
    | right =>
      change number (w :: c.tape.left) < _
      rw [number]
      omega

end UTMs.Binary14.Fixed

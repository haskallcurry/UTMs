module

public import UTMs.Binary14.Readback.Recorder
public import UTMs.Binary14.Readback.Time

/-!
# Recording the source tape while the binary machine runs

There is one read of the input before execution. Each subsequent
sample uses the cells to the right of the physical head on a D0 event.
Each sample supplies the countdown for the next one.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open StateTransition Watch

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (p : Route)

def save (first : Bool) (bits : List Bool) : Recorder.Memory (Binary.Config Q) :=
  (reader M first bits).map (fun h => (h.1,h.2*period M))

abbrev recording := Recorder.step (save M false) p.tm.step

def output (word : List Bool) : Part (Binary.Config Q) :=
  (eval (recording M p) (Binary.input .L word,save M true word)).bind fun z =>
    Part.ofOption (z.2.map Prod.fst)

theorem output_independent (N : Binary.Machine Q) (h : M.states = N.states) :
    output M p = output N p := by
  have he : save M = save N := by
    funext b w
    rw [save,save,reader_independent M N h,period_independent M N h]
  unfold output recording
  rw [he]

variable (c : Binary.Config Q) {k s t : ℕ} {d : Binary.Config Q}

/-- The recorder has saved the entire state d and has s periods left
on its countdown. The physical machine has just reached event kP. -/
def Captured (t k s : ℕ) (d : Binary.Config Q) :=
  observe M p (inputWord M c) t = Part.some (k,d,s) ∧ 0 < s ∧
  ∃ x, x ∈ monitor p.tm.step (k*period M) (start M c) ∧
    Reaches (recording M p) (start M c,save M true (inputWord M c)) (x,some (d,s*period M))

omit [DecidableEq Q] in
theorem spacing (d : Binary.Config Q) (n : ℕ) (b : Bool) : 0 < jump M d n b :=
  lt_of_le_of_lt (Nat.zero_le _) (jump_large M d n b)

theorem capture_zero : Captured M p c 0 0 (jump M c (size c) false) c := by
  have hs : save M true (inputWord M c) = some (c,jump M c (size c) false * period M) := by
    have hh := sample_of_observe M c (t := 0) (k := 0) (d := c) (j := jump M c (size c) false)
      (p := p) (visible_zero _ _ _)
    rw [sample_form,ite_eq_left rfl] at hh
    cases hf : reader M true (inputWord M c) with
    | none => rw [hf] at hh; exact (Part.eq_some_iff.mp hh).choose.elim
    | some f =>
      rw [hf] at hh
      have he : (0,f) = (0,c,jump M c (size c) false) := Part.some_injective hh
      rw [save,hf,show f = _ from congrArg Prod.snd he]; rfl
  refine ⟨visible_zero M p c,spacing _ _ _ _,start M c,?_,?_⟩
  · rw [Nat.zero_mul]; exact Part.mem_some _
  · rw [hs]; exact .refl

theorem capture_succ {a : Binary.Config Q} (h : Captured M p c t k s a)
    (hr : runFor M.step (t+1) c = some d) : ∃ l j, Captured M p c (t+1) l j d := by
  obtain ⟨hv,hs,x,hx,hreach⟩ := h
  obtain ⟨l,j,n,y,ho,_,hy,_,hrd⟩ := timed_reader M c p hr
  have hl : k+s = l := by
    have hh := ho
    rw [observe,hv,Part.bind_some] at hh
    have hm := Part.eq_some_iff.mp hh
    rw [sample] at hm
    obtain ⟨u,_,hu⟩ := Part.mem_bind_iff.mp hm
    have h' := (Option.map_eq_some_iff.mp (Part.mem_ofOption.mp hu))
    obtain ⟨v,_,he⟩ := h'
    exact congrArg Prod.fst he
  subst l
  have hj : 0 < j := by
    obtain ⟨ht,_⟩ := cursor_at M c hr
    have he := visible M p c (t+1)
    rw [Visible,ht,ho] at he
    have hh := Part.some_injective he
    rw [show j = _ from congrArg (fun z : Point Q => z.2.2) hh]
    exact spacing _ _ _ _
  rw [decide_eq_false (show k+s ≠ 0 by omega),ite_eq_right (by omega)] at hrd
  refine ⟨_,_,ho,hj,y,hy,?_⟩
  rw [Nat.add_mul,monitor_add,Part.eq_some_iff.mpr hx,Part.bind_some] at hy
  have hstep := Recorder.refresh (save M false) p.tm.step hy
    (Nat.mul_pos hs (Nat.two_pow_pos _)) a
  have he : save M false y.tape.right = some (d,j*period M) := by rw [save,hrd]; rfl
  rw [he] at hstep
  exact hreach.trans hstep

theorem captured (hr : runFor M.step t c = some d) : ∃ k s, Captured M p c t k s d := by
  induction t generalizing d with
  | zero => cases hr; exact ⟨_,_,capture_zero M p c⟩
  | succ t ih =>
    have hh := hr
    rw [runFor_add] at hh
    obtain ⟨a,ha,_⟩ := Option.bind_eq_some_iff.mp hh
    obtain ⟨k,s,hs⟩ := ih ha
    exact capture_succ M p c hs hr

end UTMs.Binary14.Poly

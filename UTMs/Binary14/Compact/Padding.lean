module

public import UTMs.Binary14.Compact.Export
public import UTMs.Binary14.Observe.Tally

/-!
# Running a byte-aligned image

Extend the right edge with any number of zero bits. A right move
beyond the represented portion of the original tape can absorb one
of these blanks. Everything up to and including the head remains equal.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List StateTransition Watch

namespace Padding

def extra (c : Config) (n : ℕ) : Config :=
  ⟨c.state,c.tape.left,c.tape.read,c.tape.right ++ replicate n false⟩

def More (x y : Config) := ∃ n, y = extra x n

theorem start (q : State) (xs : Bits) (n : ℕ) :
    More (Binary.input q xs) (Binary.input q (xs ++ replicate n false)) := by
  cases xs with
  | cons => exact ⟨n,rfl⟩
  | nil => cases n with
    | zero => exact ⟨0,rfl⟩
    | succ n => exact ⟨n,rfl⟩

variable (T : Binary.Machine State)

theorem one (x : Config) (n : ℕ) :
    ∃ k, T.step (extra x n) = (T.step x).map (fun d => extra d k) := by
  rcases x with ⟨q,l,b,r⟩
  simp only [Binary.Machine.step, Binary.Machine.fetch, extra]
  cases T.table q b with
  | none => exact ⟨0, rfl⟩
  | some a =>
    rcases a with ⟨z,dir,t⟩
    cases dir with
    | left => exact ⟨n, rfl⟩
    | right =>
      cases r with
      | cons => exact ⟨n,rfl⟩
      | nil => cases n with
        | zero => exact ⟨0,rfl⟩
        | succ n => exact ⟨n,rfl⟩

theorem respects : Respects T.step T.step More := by
  rintro x _ ⟨n,rfl⟩
  obtain ⟨k,hk⟩ := one T x n
  cases h : T.step x with
  | none => rw [h] at hk; exact hk
  | some y => rw [h] at hk; exact ⟨_,⟨k,rfl⟩,.single hk⟩

theorem logged_respects : Respects (logged T.step) (logged T.step)
    (fun p q => More p.1 q.1 ∧ p.2 = q.2) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ ⟨⟨n,he⟩,hi⟩
  change y = extra x n at he
  change i = j at hi
  subst y j
  obtain ⟨k,hk⟩ := one T x n
  simp only [logged, hk]
  cases h : T.step x with
  | none => rfl
  | some y =>
    exact ⟨(extra y k, if Event x then i+1 else i), ⟨⟨k,rfl⟩, rfl⟩,
      .single (by rw [logged, hk, h]; rfl)⟩

theorem mapped {α β : Type} {f : α → Option α} {R : α → α → Prop}
    (h : Respects f f R) (read : α → β) (hr : ∀ {u v}, R u v → read v = read u)
    {x y : α} (he : R x y) : (eval f y).map read = (eval f x).map read := by
  by_cases hh : (eval f x).Dom
  · obtain ⟨d,hd⟩ := Part.dom_iff_mem.mp hh
    obtain ⟨z,hz,hv⟩ := tr_eval h he hd
    rw [Part.eq_some_iff.mpr hd, Part.eq_some_iff.mpr hv]
    exact congrArg Part.some (hr hz)
  · have hn := mt (tr_eval_dom h he).mp hh
    exact Part.ext (fun v => iff_of_false (fun hv => hn hv.choose) (fun hv => hh hv.choose))

theorem same_count {x y : Config} (h : More x y) : tally T.step y = tally T.step x :=
  mapped (logged_respects T) Prod.snd (fun h => h.2.symm) ⟨h,rfl⟩

theorem same_output {x y : Config} (h : More x y) (f : ℕ → ℕ) :
    (eval T.step y).map (fun c => f (Result.gap c.tape)) =
      (eval T.step x).map (fun c => f (Result.gap c.tape)) :=
  mapped (respects T) _ (by rintro u _ ⟨n,rfl⟩; rfl) h

end Padding

open State

variable {Q : Type} [DecidableEq Q] (T : Binary.Machine Q) (c : Binary.Config Q)

def fileWord := Buffer.unpack (image T c).output

theorem file_padding : Padding.More (Binary.input L (inputWord T c)) (Binary.input L (fileWord T c)) := by
  rw [fileWord, exported]
  exact Padding.start _ _ _

theorem file_universal {r : State} (h : r = C ∨ r = L ∨ r = M) :
    (eval (variant r).step (Binary.input L (fileWord T c))).map
      (fun y => readGap (Result.gap y.tape)) = (eval T.step c).map Result.answer :=
  (Padding.same_output _ (file_padding T c) _).trans (variants T c h)

end UTMs.Binary14.Compact

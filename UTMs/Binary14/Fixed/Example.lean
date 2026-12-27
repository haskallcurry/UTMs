module

public import UTMs.Binary14.Fixed.Gap
public import UTMs.Binary14.Coverage
public import UTMs.Trace

/-!
# The first halting count, its two neighbours and a numerical output

The inner computation can reach a rightward sweep that repeats every
fourteen transitions while growing the written tape. This gives
divergence proofs for the small counts without any time cutoff.
-/

@[expose] public section

namespace UTMs.Binary14.Fixed.Example

open StateTransition State Result

def sweep (l : List Bool) : Config := ⟨U, false :: l, false, []⟩

theorem advance (l : List Bool) :
    runFor step 14 (sweep l) = some (sweep (true :: false :: true :: false :: l)) := by rfl

theorem forever (l : List Bool) (n : ℕ) :
    ∃ r, runFor step (14*n) (sweep l) = some (sweep r) := by
  induction n with
  | zero => exact ⟨l, rfl⟩
  | succ n ih =>
    obtain ⟨r, hr⟩ := ih
    rw [Nat.mul_succ, runFor_add, hr, Option.bind_some]
    exact ⟨_, advance r⟩

theorem escape {x : Config} {l : List Bool} {m : ℕ}
    (h : runFor step m x = some (sweep l)) : ¬ Halts step x := by
  rw [Halts, reaches_eval (reaches_of_runFor h)]
  intro hh
  obtain ⟨c, hc, hs⟩ := UTMs.halts_iff.mp hh
  obtain ⟨n, hn⟩ := runFor_of_reaches hc
  obtain ⟨r, hr⟩ := forever l (n+1)
  rw [show 14*(n+1) = n + (13*n+13+1) by omega, runFor_add, hn,
    Option.bind_some, runFor, hs] at hr
  contradiction

theorem blank : ¬ Halts step (Binary.input L []) :=
  escape (m := 5) (l := [true,false]) rfl

theorem one : ¬ Halts step (Binary.input L [true]) :=
  escape (m := 8) (l := [true,false,true,false]) rfl

theorem zero_one : ¬ Halts step (Binary.input L [false,true]) :=
  escape (m := 7) (l := [true,false,true,false]) rfl

theorem before_six (k : ℕ) (hk : k < 6) : ¬ Halts step (Binary.input L (input k)) := by
  rw [all_counts]
  have hc : inner k = [] ∨ inner k = [true] ∨ inner k = [false,true] := by
    have hu : ∀ i : Fin 6, inner i.val = [] ∨ inner i.val = [true] ∨
        inner i.val = [false,true] := by decide +kernel
    exact hu ⟨k,hk⟩
  rcases hc with h|h|h
  · rw [h]; exact blank
  · rw [h]; exact one
  · rw [h]; exact zero_one

def stopped (n : ℕ) : Binary.Config Q :=
  ⟨some C, [], false, [false,true,false,true,true,false,true,false] ++ List.replicate n false⟩

theorem six (r : State) (h : r = C ∨ r = L ∨ r = M) :
    ∃ z ∈ eval (variant r).step (Binary.input L (input 6)),
      gap z.tape = 343609882018787017487850831717742302549344518147 := by
  have hr : runFor source.step 13 (load [false,true,true]) = some (stopped 0) := by decide +kernel
  have hu := output_length_variant h hr rfl
  rw [show Binary.number [false,true,true] = 6 by rfl] at hu
  exact hu

theorem least (r : State) (h : r = C ∨ r = L ∨ r = M) :
    IsLeast {k | Halts (variant r).step (Binary.input L (input k))} 6 := by
  constructor
  · obtain ⟨z, hz, _⟩ := six r h
    exact hz.choose
  · intro k hk
    exact Nat.le_of_not_gt (fun hl => before_six k hl ((Variant.equivalent h _).mp hk))

theorem seven (r : State) (h : r = C ∨ r = L ∨ r = M) :
    ¬ Halts (variant r).step (Binary.input L (input 7)) := by
  intro hh
  exact blank ((halts []).mp ((Variant.equivalent h _).mp hh))

/-- The same inner word 11 with the full preamble. -/
theorem padded :
    ∃ z ∈ eval machine.step (Binary.input L (input 223)),
      gap z.tape = 316670867268673384717127835661752866152143910510526467 ∧
        read (gap z.tape) = 1 := by
  have hr : runFor source.step 18 (load (Repeat.preamble [true,true])) = some (stopped 4) := by
    decide +kernel
  obtain ⟨z, hz, he⟩ := output_length hr rfl
  refine ⟨z, hz, he, ?_⟩
  have hu : compute id [true,true] = Part.some 1 := by
    let d : Config := ⟨C, [false,true,false,true,true,false,true,false], false, []⟩
    have hs : runFor step 11 (Binary.input L [true,true]) = some d := rfl
    have hm : d ∈ eval step (Binary.input L [true,true]) :=
      mem_eval.mpr ⟨reaches_of_runFor hs, rfl⟩
    rw [compute, Part.eq_some_iff.mpr hm]
    rfl
  rw [← self_simulation, Repeat.count, compute, Part.eq_some_iff.mpr hz] at hu
  exact Part.some_injective hu

end UTMs.Binary14.Fixed.Example

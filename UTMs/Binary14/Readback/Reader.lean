module

public import UTMs.Binary14.Readback.Observe

/-!
# An observer independent of the source transitions

The observer uses only the ordered list of source state names, the
input word and the right-hand cells seen at D0 events. The initial
call reads the entire input word. Subsequent calls read just the
cells strictly to the right of the physical head.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List State Watch

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

def reader (first : Bool) (bits : List Bool) :=
  let T := (target M).rules
  let body := if first then bits.drop (2^(T.depth+1)+4) else bits
  decode (T.parse (Observe.trim body)).data

theorem sample_form (p : Route) (w : List Bool) (k : ℕ) :
    sample M p w k =
      if k = 0 then Part.ofOption ((reader M true w).map fun h => (k,h))
      else (monitor p.tm.step (k*period M) (Binary.input L w)).bind fun x =>
        Part.ofOption ((reader M false x.tape.right).map fun h => (k,h)) := by
  rw [sample,Compact.Rules.measure]
  split
  · rw [Part.bind_some]; rfl
  · rw [Part.bind_map]; rfl

variable (N : Binary.Machine Q) (h : M.states = N.states)
include h

theorem period_independent : period M = period N := by rw [period_eq,period_eq,h]

theorem reader_independent : reader M = reader N := by
  have he : (target M).letters = (target N).letters := by
    simp only [target,Parity.Controller.gate,machine,h]
  have hs : (target M).rules.size = (target N).rules.size := by rw [label_count,label_count,h]
  have hl : (target M).rules.label = (target N).rules.label := by
    change (target M).label = (target N).label
    funext j
    rw [Parity.Gate.label,Parity.Gate.label,he]
  have hi : (target M).rules.identify = (target N).rules.identify := by
    funext w
    simp only [Compact.Rules.identify,Compact.Rules.before,Compact.Rules.h,Compact.Rules.width,
      Compact.Rules.u,Compact.Rules.s,Compact.Rules.exp,Compact.Rules.k,Compact.Rules.rank,hs,hl]
  funext b w
  simp only [reader,Compact.Rules.parse,hi,
    Compact.Rules.cells,Compact.Rules.h,Compact.Rules.width,Compact.Rules.u,Compact.Rules.s,
    Compact.Rules.exp,Compact.Rules.k,Compact.Rules.depth,Compact.Rules.scale,Compact.Rules.rank,
    hs]

theorem independent (p : Route) (w : List Bool) : observe M p w = observe N p w := by
  have hh (k : ℕ) : sample M p w k = sample N p w k := by
    rw [sample_form,sample_form,reader_independent M N h,period_independent M N h]
  funext n
  induction n with
  | zero => exact hh _
  | succ n ih =>
    rw [observe,observe,ih]
    exact congrArg (Part.bind _) (funext fun z => hh (z.1+z.2.2))

theorem with_reader (p : Route) (c : Binary.Config Q) (j : ℕ) :
    (observe N p (inputWord M c) j).map (fun z => z.2.1) = Part.ofOption (runFor M.step j c) := by
  rw [← independent M N h,full_trace]

end UTMs.Binary14.Poly

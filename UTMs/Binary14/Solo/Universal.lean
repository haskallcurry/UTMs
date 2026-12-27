module

public import UTMs.Binary14.Solo.Program
public import UTMs.Binary14.Reduce.ReadBit

/-!
# The compiled file on the twelve physical tables

The final gap and the total D0 count both preserve the bit under
the head at the source halt. Both observations are undefined if the
source keeps going. Extra blanks for byte alignment are allowed.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List StateTransition Watch
open Poly (read readD)

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q) (r : Route)
    {w : List Bool} (hw : Compact.Padding.More (Binary.input .L (word M c)) (Binary.input .L w))

include hw

theorem halts : Halts r.tm.step (Binary.input .L w) ↔ Halts M.step c := by
  refine ((certified M).binary 0 (active M c) r hw).trans ?_
  exact (packet_simulation M).halts_iff ⟨_,load_stores c,rfl⟩

theorem measures {k : ℕ}
    (hk : runFor (table M).tick k (initial M c) = some ⟨3,[]⟩) :
    Reduce.Observed r w (Poly.finalGap (rules M).scale k) (Compact.totalD (rules M).scale k) := by
  have hh := (certified M).measures 0 (active M c) r hk hw
  dsimp only at hh
  rw [Nat.zero_add] at hh
  exact hh

theorem universal :
    (eval r.tm.step (Binary.input .L w)).map (fun z => read (Result.gap z.tape)) =
      (eval M.step c).map (fun d => d.tape.read) ∧
    (tally r.tm.step (Binary.input .L w)).map readD =
      (eval M.step c).map (fun d => d.tape.read) := by
  apply Reduce.read_bit M c r w (rules M).scale (halts M c r hw)
  intro d t ht hs
  obtain ⟨k,_,hb,hk⟩ := complete M ht hs
  exact ⟨k,hb,measures M c r hw hk⟩

omit hw in
theorem file_universal :
    (eval r.tm.step (Binary.input .L (fileWord M c))).map (fun z => read (Result.gap z.tape)) =
      (eval M.step c).map (fun d => d.tape.read) ∧
    (tally r.tm.step (Binary.input .L (fileWord M c))).map readD =
      (eval M.step c).map (fun d => d.tape.read) :=
  universal M c r (padding M c)

end UTMs.Binary14.Solo

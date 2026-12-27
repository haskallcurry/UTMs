module

public import UTMs.Binary14.Solo.Rules

/-!
# Four header packets

On the third pass the position increases from p to 3. The records
then bring it to 3-p. The fourth pass either returns directly to zero
or wraps once to make room for a new record.
-/

@[expose] public section

namespace UTMs.Binary14.Solo.Controller

open List Slot
open Compact (pass)

variable {σ α : Type} [DecidableEq σ] [DecidableEq α] (P : Controller σ α) {s : σ}

omit [DecidableEq σ] [DecidableEq α] in
theorem write_header (s : σ) (i : Fin 4) (k : Header) :
    P.write (header s i k) = prefixWrite s (P.stop s) (P.next s) (P.push s) i k := by
  funext q t
  rfl

theorem header_start (h : P.stop s = none) :
    pass P.rules 0 (heads s .start) = (0,heads s .wait) := by
  simp only [heads,pass,rules,Compact.Rules.out,move,write_header,prefixMove,prefixWrite,h]
  rfl'

theorem header_wait (s : σ) (p : ℕ) (hp : p < 4) :
    pass P.rules p (heads s .wait) = (p,heads s (.trim (residue p))) := by
  rcases p with _|_|_|_|p <;> first | omega | rfl'

theorem header_trim (s : σ) (p : ℕ) (hp : p < 4) :
    pass P.rules p (heads s (.trim (residue p))) = (3,heads s (.reset (residue p))) := by
  rcases p with _|_|_|_|p <;> first | omega | rfl'

theorem header_reset (s : σ) (p : ℕ) (hp : p < 4) :
    pass P.rules (3-p) (heads s (.reset (residue p))) =
      (0,heads (P.next s p) .start ++ records (P.next s p) .start (P.push s p).toList) := by
  have he : (residue p).val = p := Nat.mod_eq_of_lt hp
  cases h : P.push s p <;>
    simp only [heads,pass,rules,Compact.Rules.out,move,write_header,prefixMove,prefixWrite,he,h]
  all_goals rcases p with _|_|_|_|p <;> first | omega | rfl'

theorem records_reset (s : σ) (xs : List α) :
    pass P.rules 0 (records s .reset xs) = (0,records s .start xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have he : pass P.rules 0 [body s x .reset] = (0,[body s x .start]) := by rfl'
    exact Compact.pass_append he ih

end UTMs.Binary14.Solo.Controller

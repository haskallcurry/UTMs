module

public import UTMs.Binary14.Solo.Header

/-!
# Scanning one record at a time

Position q on the first pass corresponds to position 3-q on the
third pass. A forward wrap at 3 deposits a pad. Exactly there, a
backward wrap from zero deletes the pad and retains the record.
-/

@[expose] public section

namespace UTMs.Binary14.Solo.Controller

open List Slot Parity
open Compact (pass pass_append)

variable {σ α : Type} (P : Controller σ α) {s : σ}

theorem write_start (h : P.stop s = none) (x : α) :
    P.write (body s x .start) = fun q t =>
      if P.signal s x ∧ q = 3 ∧ t = 0 then pad
      else body s x (.wait (residue q) (P.signal s x && q != 3)) := by
  funext q t
  simp [write,h]

def waitFor (s : σ) (x : α) (q : ℕ) (b : Bool) : List (Slot σ α) :=
  (if b ∧ q = 3 then [pad] else []) ++ [body s x (.wait (residue q) (b && q != 3))]

def trimFor (s : σ) (x : α) (q : ℕ) (b : Bool) : List (Slot σ α) :=
  (if b ∧ q = 3 then [Slot.drop] else []) ++ [body s x (.trim (b && q != 3))]

variable [DecidableEq σ] [DecidableEq α]

theorem read_one (h : P.stop s = none) (x : α) (q : ℕ) (hq : q < 4) :
    pass P.rules q [body s x .start] =
      ((q+(P.signal s x).toNat)%4,waitFor s x q (P.signal s x)) := by
  simp only [pass,rules,Compact.Rules.out,move,h,write_start P h]
  cases P.signal s x <;> rcases q with _|_|_|_|q <;> first | omega | rfl'

theorem edit_one (s : σ) (x : α) (q p : ℕ) (hq : q < 4) (hp : p < 4) (b : Bool) :
    pass P.rules p (waitFor s x q b) =
      (p,trimFor (P.next s p) (P.edit s x q p) q b) := by
  rcases p with _|_|_|_|p
  all_goals try omega
  all_goals cases b <;> rcases q with _|_|_|_|q <;> first | omega | rfl'

theorem trim_one (s : σ) (x : α) (q : ℕ) (hq : q < 4) (b : Bool) :
    pass P.rules (3-q) (trimFor s x q b) =
      (3-(q+b.toNat)%4,[body s x .reset]) := by
  cases b <;> rcases q with _|_|_|_|q <;> first | omega | rfl'

omit [DecidableEq σ] [DecidableEq α] in
theorem sizes (s t : σ) (x y : α) (q : ℕ) (hq : q < 4) (b : Bool) :
    (waitFor s x q b).length = 1+(q+b.toNat)/4 ∧
    (trimFor t y q b).length = 1+(q+b.toNat)/4 := by
  cases b <;> rcases q with _|_|_|_|q <;> first | omega | exact ⟨rfl,rfl⟩

theorem passes (h : P.stop s = none) (xs : List α) (q p : ℕ) (hq : q < 4) (hp : p < 4) :
    let a := q+marks (P.signal s) xs
    let ys := scanFrom (P.signal s) (fun x b => P.edit s x b p) q xs
    ∃ vs ws, vs.length = xs.length + a/4 ∧ ws.length = xs.length + a/4 ∧
      pass P.rules q (records s .start xs) = (a%4,vs) ∧
      pass P.rules p vs = (p,ws) ∧
      pass P.rules (3-q) ws = (3-a%4,records (P.next s p) .reset ys) := by
  induction xs generalizing q with
  | nil =>
    have he : q%4 = q := Nat.mod_eq_of_lt hq
    have hz : q/4 = 0 := Nat.div_eq_of_lt hq
    exact ⟨[],[],by simp [marks,hz],by simp [marks,hz],by simp [records,pass,marks,he],rfl,
      by simp [scanFrom,records,pass,marks,he]⟩
  | cons x xs ih =>
    let b := P.signal s x
    obtain ⟨vs,ws,hv,hw,ha,hb,hc⟩ := ih ((q+b.toNat)%4) (Nat.mod_lt _ (by decide))
    have he : ((q+b.toNat)%4+marks (P.signal s) xs)%4 =
        (q+marks (P.signal s) (x::xs))%4 := by
      rw [marks_cons,Nat.mod_add_mod,Nat.add_assoc]
    rw [he] at ha hc
    obtain ⟨h₁,h₂⟩ := sizes s (P.next s p) x (P.edit s x q p) q hq b
    refine ⟨waitFor s x q b ++ vs,trimFor (P.next s p) (P.edit s x q p) q b ++ ws,
      ?_,?_,pass_append (P.read_one h x q hq) ha,pass_append (P.edit_one s x q p hq hp b) hb,
      pass_append (P.trim_one (P.next s p) (P.edit s x q p) q hq b) hc⟩
    · rw [length_append,h₁,hv,length_cons,marks_cons]; unfold b; omega
    · rw [length_append,h₂,hw,length_cons,marks_cons]; unfold b; omega

end UTMs.Binary14.Solo.Controller

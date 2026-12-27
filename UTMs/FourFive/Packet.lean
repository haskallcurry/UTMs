module

public import UTMs.FourFive.Chunk
public import UTMs.Binary14.Compact.Frame

/-!
# Four-position packets on the five-symbol tape

Each full packet increases the span by the number of appends, 200h.
The final partial packet lies in the idle part of the program.
-/

@[expose] public section

namespace UTMs.FourFive

open List StateTransition
open Binary14.Compact (Rules Frame physical physical_length physical_append idle skip advance_lt)

theorem counts (p : Bits) : p.count false + p.count true = p.length := by
  induction p with
  | nil => rfl
  | cons b p ih => cases b <;> simp <;> omega

variable {α : Type} {T : Rules α} (P : Frame T)

theorem safe : Safe P.program :=
  safe_tail _ _ (by have := P.h_pos; omega)

theorem ends : P.program = P.program.dropLast ++ [true] := by
  have he : idle (5*P.h) = replicate (2*(5*P.h)-1) true ++ [true] := by
    have := P.h_pos
    rw [idle, ← replicate_succ', Nat.sub_add_cancel (by omega)]
  rw [Frame.program, he, ← append_assoc, dropLast_concat]

def Holds (n : ℕ) (c : Binary14.Counter.Cfg α) (s : Config) : Prop :=
  c.pos < 4 ∧ ∃ u v, P.Packed c.data u ∧ v.length = c.pos*P.unitSize ∧
    Ready P.depth P.program n (physical (u ++ v)) s

variable {P} {n : ℕ} {c e : Binary14.Counter.Cfg α} {s : Config}

theorem Holds.next (h : Holds P n c s) (hc : T.tick c = some e) :
    ∃ z, Holds P (n+200*P.h) e z ∧ Reaches₁ step s z := by
  rcases c with ⟨q,xs⟩
  obtain ⟨hq,u,v,hu,hv,hr⟩ := h
  change P.Packed xs u at hu
  cases hu with
  | nil => cases hc
  | @cons x xs p rest hp hrest =>
    cases hc
    obtain ⟨w,r,hw,he,hout⟩ := P.output x hq hv
    have ht := P.read hp
    have heq : P.program.count false = 200*P.h := by
      have hh := counts P.program
      rw [count_deletes ht.chunk, physical_length, ht.cost] at hh
      omega
    have hn : physical p ≠ [] := length_pos_iff.mp
      (by rw [physical_length,hp.1,Frame.period]; have := P.h_pos; omega)
    rw [append_assoc,physical_append] at hr
    obtain ⟨z,hz,_,he'⟩ := process ht.chunk (safe P) [] (physical (rest ++ v))
      (by rw [append_nil,P.program_length x]) (by rw [append_nil]; exact hr)
    rw [nil_append, heq, ← physical_append, append_assoc, hout, ← append_assoc] at hz
    exact ⟨z,⟨advance_lt _ _,_,_,hrest.append hw,he,hz⟩,he' hn⟩

theorem Holds.many {k : ℕ} (h : Holds P n c s) (hc : runFor T.tick k c = some e) :
    ∃ z, Holds P (n+k*(200*P.h)) e z ∧ Reaches step s z := by
  induction k generalizing n s c with
  | zero =>
    cases hc
    rw [Nat.zero_mul, Nat.add_zero]
    exact ⟨s,h,.refl⟩
  | succ k ih =>
    rw [runFor] at hc
    obtain ⟨u,hu,hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨y,hy,hr⟩ := h.next hu
    obtain ⟨z,hz,he⟩ := ih hy hc
    rw [Nat.succ_mul, Nat.add_comm (k*(200*P.h)), ← Nat.add_assoc]
    exact ⟨z,hz,hr.to_reflTransGen.trans he⟩

variable [Nonempty α]

theorem Holds.stop {q : ℕ} (h : Holds P n ⟨q,[]⟩ s) :
    ∃ z ∈ eval step s, measure z.tape = n := by
  obtain ⟨hq,u,v,hu,hv,hr⟩ := h
  change P.Packed [] u at hu
  cases hu
  change q < 4 at hq
  change v.length = q*P.unitSize at hv
  have hlt : v.length < P.before := by
    rw [hv, Frame.unitSize, ← Nat.mul_assoc]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right P.h (by omega)) P.before_gt
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨r,hp⟩ : ∃ r, P.program = idle v.length ++ r := by
    have he : idle P.before = idle v.length ++ idle (P.before-v.length) := by
      rw [idle, idle, idle, replicate_append_replicate, ← Nat.mul_add,
        Nat.add_sub_of_le hlt.le]
    rw [Frame.program, he, append_assoc, append_assoc]
    exact ⟨_,rfl⟩
  have hl := P.program_length x
  rw [hp] at hr hl
  obtain ⟨y,hy,he,_⟩ := process (skip v).chunk (safe_idle _) r [] hl (by
    rw [append_nil]; exact hr)
  rw [show (idle v.length).count false = 0 by simp [idle,count_replicate],
    Nat.add_zero] at hy
  rw [reaches_eval he]
  exact finish (by rwa [length_append, Nat.add_comm, ← length_append]) hy

def Represents (P : Frame T) (c : Binary14.Counter.Cfg α) (s : Config) := ∃ n, Holds P n c s

theorem simulates (P : Frame T) : Simulates T.tick step (Represents P) where
  step := by
    rintro c s e ⟨_,h⟩ hc
    obtain ⟨z, hz, hr⟩ := h.next hc
    exact ⟨_,⟨_,hz⟩,hr⟩
  stop := by
    rintro ⟨q,xs⟩ _ ⟨_,h⟩ hc
    cases xs with
    | nil =>
      obtain ⟨_,hz,_⟩ := h.stop
      exact hz.choose
    | cons => cases hc

end UTMs.FourFive

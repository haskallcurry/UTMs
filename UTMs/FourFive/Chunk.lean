module

public import UTMs.FourFive.Bit

/-!
# A block of complete runs

The final three commands are deletions whenever a block contains an
append. This leaves an unread suffix whenever the open gate must send
C across the queue. The cleanup uses only deletions.
-/

@[expose] public section

namespace UTMs.FourFive

open List StateTransition
open Binary14 (cmds Chunk)

def Safe (p : Bits) : Prop :=
  ∀ a b, p = a ++ false :: b → 3 ≤ b.count true

theorem Safe.tail {p : Bits} (a : Bits) (h : Safe (a ++ p)) : Safe p := by
  rintro b c rfl
  exact h (a ++ b) c (append_assoc ..).symm

theorem safe_tail (p : Bits) (n : ℕ) (hn : 3 ≤ n) : Safe (p ++ replicate n true) := by
  intro a b he
  rcases append_eq_append_iff.mp he with ⟨z,_,hz⟩ | ⟨z,_,hz⟩
  · have hh : false ∈ replicate n true := by rw [hz]; simp
    simp at hh
  · cases z with
    | nil =>
      have hh : false ∈ replicate n true := by rw [← nil_append (replicate n true), ← hz]; simp
      simp at hh
    | cons x z =>
      rw [cons_append] at hz
      have hh := (cons.inj hz).2
      rw [hh, count_append, count_replicate_self]
      omega

theorem safe_idle (n : ℕ) : Safe (replicate n true) := by
  intro a b he
  have hh : false ∈ replicate n true := by rw [he]; simp
  simp at hh

theorem count_deletes {p u v : Bits} (h : Chunk p u v) : p.count true = u.length := by
  induction h with
  | nil => rfl
  | cons k b _ ih =>
    simp [cmds, count_replicate, ih]

theorem safe_suffix {p u v : Bits} {k : ℕ} (h : Chunk p u v) (hs : Safe (cmds k ++ p))
    (hk : 0 < k) : 2 ≤ u.length := by
  cases k with
  | zero => omega
  | succ k =>
    have hh := hs (replicate k false) (true :: p) (by
      rw [cmds, replicate_succ' (n := k), append_assoc, append_assoc]; rfl)
    rw [count_cons_self, count_deletes h] at hh
    omega

theorem process {p u v : Bits} {d n : ℕ} {c : Config} (h : Chunk p u v)
    (hs : Safe p) (r xs : Bits) (hp : (p ++ r).length = 2^d)
    (ht : Ready d (p ++ r) n (u ++ xs) c) :
    ∃ c', Ready d (r ++ p) (n + p.count false) (xs ++ v) c' ∧ Reaches step c c' ∧
      (u ≠ [] → Reaches₁ step c c') := by
  induction h generalizing r xs c n with
  | nil =>
    rw [nil_append] at ht
    rw [append_nil, append_nil, count_nil, Nat.add_zero]
    exact ⟨c, ht, .refl, fun hn => False.elim (hn rfl)⟩
  | @cons p u v k b h ih =>
    rw [append_assoc, cons_append] at ht
    rw [append_assoc] at hp
    obtain ⟨y,hy,hr⟩ := single_run hp ht
      (fun hk => by rw [length_append]; exact le_trans (safe_suffix h hs hk) (by omega))
    rw [append_assoc, append_assoc] at hy
    have hl : (p ++ (r ++ cmds k)).length = 2^d := by
      simp only [length_append] at hp ⊢
      omega
    obtain ⟨z,hz,he,_⟩ := ih (hs.tail _) _ _ hl hy
    rw [← append_assoc r, ← append_assoc xs, count_append,
      show (cmds k).count false = k by simp [cmds], ← Nat.add_assoc]
    have hh := hr.trans_left he
    exact ⟨_,hz,hh.to_reflTransGen,fun _ => hh⟩

theorem finish {d n : ℕ} {p : Bits} {c : Config} (hp : p.length = 2^d)
    (h : Ready d p n [] c) : ∃ z ∈ eval step c, measure z.tape = n := by
  obtain ⟨u,g,a,w,rfl,hw,rfl,rfl⟩ := h
  obtain ⟨rfl,rfl⟩ := stream_nil hw
  exact empty (by simpa using hp)

end UTMs.FourFive

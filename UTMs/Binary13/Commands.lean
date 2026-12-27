module

public import UTMs.Binary13.Queue

/-!
# Consecutive deletions and one append

When the queue has odd zero parity, deleting a word x and then
appending writes a token whose zero parity is exactly that of x.
-/

@[expose] public section

namespace UTMs.Binary13

open State List StateTransition
open Binary14 (Valid)

def atTurn (d n g : ℕ) (cmds w : List Bool) :=
  turn (program d n cmds) (queue (g+2) w)

theorem deletion {b : Bool} {w : List Bool} (h : Valid (b :: w)) (d n g : ℕ) (cs : List Bool)
    (hc : cs.length + 1 = 2^d) :
    Reaches₁ step (atTurn d n g (true :: cs) (b :: w))
      (atTurn d (n+1) (g+1) (cs ++ [true]) w) ∧ Last (program d (n+1) (cs ++ [true])) := by
  have hs := scan d n true cs hc
  rw [atTurn,atTurn,program_succ]
  refine ⟨(read_command hs _).trans_left ((pop h _ _).trans ?_),ends_D hs⟩
  obtain ⟨a,ha⟩ := ends_D hs
  rw [ha]
  exact return_D _ _

theorem deletion_fails (d n g : ℕ) (cs : List Bool) (hc : cs.length + 1 = 2^d) :
    Halts step (atTurn d n g (true :: cs) []) :=
  halts_of_reaches (read_command (scan d n true cs hc) _).to_reflTransGen (empty_pop _ _)

theorem addition {w : List Bool} (h : Valid w) (d n g : ℕ) (cs : List Bool)
    (hc : cs.length + 1 = 2^d) (hl : Last (program d n (false :: cs))) :
    Reaches₁ step (atTurn d n g (false :: cs) w)
      (atTurn d (n+1) g (cs ++ [false]) (w ++ token (!zeros w))) := by
  have hs := scan d n false cs hc
  rw [atTurn,atTurn,program_succ]
  refine (read_command hs _).trans_left ((push h _ _).trans ?_)
  obtain ⟨a,ha⟩ := ends_A hs hl
  rw [ha]
  exact return_A _ _

theorem deletes {x w : List Bool} (hx : x ≠ []) (h : Valid (x ++ w)) (d n g : ℕ)
    (cs : List Bool) (hc : x.length + cs.length = 2^d) :
    Valid w ∧ Last (program d (n+x.length) (cs ++ replicate x.length true)) ∧
      Reaches₁ step (atTurn d n g (replicate x.length true ++ cs) (x ++ w))
        (atTurn d (n+x.length) (g+x.length) (cs ++ replicate x.length true) w) := by
  induction x generalizing n g cs with
  | nil => contradiction
  | cons b x ih =>
    rw [length_cons,replicate_succ,cons_append,cons_append]
    rw [cons_append] at h
    rw [length_cons] at hc
    obtain ⟨hr,hl⟩ := deletion h d n g (replicate x.length true ++ cs) (by
      simp only [length_append,length_replicate]; omega)
    by_cases hz : x = []
    · subst x
      exact ⟨h.tail,hl,hr⟩
    · obtain ⟨hv,he,ht⟩ := ih hz h.tail (n+1) (g+1) (cs ++ [true]) (by simp; omega)
      rw [show n+(x.length+1) = n+1+x.length by omega,
        show g+(x.length+1) = g+1+x.length by omega]
      rw [append_assoc, singleton_append] at he ht
      rw [append_assoc] at hr
      exact ⟨hv,he,hr.trans ht⟩

theorem shortage {w : List Bool} (h : Valid w) (d n g k : ℕ) (cs : List Bool)
    (hc : k + cs.length = 2^d) (hk : w.length < k) :
    Halts step (atTurn d n g (replicate k true ++ cs) w) := by
  induction w generalizing n g cs k with
  | nil =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [replicate_succ,cons_append]
      exact deletion_fails _ _ _ _ (by simp; omega)
  | cons b w ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [length_cons] at hk
      rw [replicate_succ,cons_append]
      have ht := (deletion h d n g (replicate k true ++ cs) (by simp; omega)).1
      rw [append_assoc] at ht
      exact halts_of_reaches ht.to_reflTransGen
        (ih h.tail _ _ _ _ (by simp; omega) (by omega))

def commands (k : ℕ) := replicate k true ++ [false]

@[simp] theorem commands_length (k : ℕ) : (commands k).length = k+1 := by simp [commands]

def Good (w : List Bool) := Valid w ∧ zeros w = true

theorem group {x w : List Bool} (hx : x ≠ []) (h : Good (x ++ w)) (d n g : ℕ)
    (cs : List Bool) (hc : x.length+1 + cs.length = 2^d) :
    Good (w ++ token (zeros x)) ∧
      Reaches₁ step (atTurn d n g (commands x.length ++ cs) (x ++ w))
        (atTurn d (n+(x.length+1)) (g+x.length) (cs ++ commands x.length)
          (w ++ token (zeros x))) := by
  obtain ⟨hv,hl,ht⟩ := deletes hx h.1 d n g (false :: cs) (by rw [length_cons]; omega)
  have he := h.2
  rw [zeros_append] at he
  have hz : (!zeros w) = zeros x := by revert he; cases zeros w <;> cases zeros x <;> decide
  refine ⟨⟨hv.append (valid_token _),by rw [zeros_append,zeros_token,Bool.xor_comm,he]⟩,?_⟩
  rw [cons_append] at hl ht
  have ha := addition hv d (n+x.length) (g+x.length) _ (by simp; omega) hl
  rw [hz,append_assoc] at ha
  rw [commands,append_assoc,← Nat.add_assoc]
  exact ht.trans ha

end UTMs.Binary13

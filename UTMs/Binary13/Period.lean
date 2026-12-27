module

public import UTMs.Binary13.Commands

/-!
# Running a full period

A partition of an input word determines one token per part.
A complete run is still possible when later groups read tokens just
written by earlier groups. This observation will be used at shutdown.
-/

@[expose] public section

namespace UTMs.Binary13

open List StateTransition

def raw (ts : List Bool) := ts.flatMap token

@[simp] theorem raw_nil : raw [] = [] := rfl
@[simp] theorem raw_cons (b : Bool) (ts : List Bool) :
    raw (b :: ts) = token b ++ raw ts := rfl
@[simp] theorem raw_append (u v : List Bool) : raw (u ++ v) = raw u ++ raw v := flatMap_append

theorem raw_valid (ts : List Bool) : Binary14.Valid (raw ts) := by
  induction ts with
  | nil => exact .nil
  | cons b ts ih => exact (valid_token b).append ih

def code (ks : List ℕ) := ks.flatMap commands

@[simp] theorem code_cons (k : ℕ) (ks : List ℕ) : code (k::ks) = commands k ++ code ks := rfl

theorem code_length (ks : List ℕ) : (code ks).length = ks.sum + ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [code_cons,length_append,commands_length,ih,sum_cons,length_cons]; omega

inductive Reads : List ℕ → List Bool → List Bool → Prop
  | nil : Reads [] [] []
  | cons {x xs ts : List Bool} {ks : List ℕ} (hx : x ≠ []) (h : Reads ks xs ts) :
      Reads (x.length :: ks) (x ++ xs) (zeros x :: ts)

variable {ks : List ℕ} {xs ts : List Bool}

theorem Reads.lengths (h : Reads ks xs ts) : ks.sum = xs.length ∧ ks.length = ts.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons hx _ ih => simp [ih.1,ih.2]

structure Period where
  groups : List ℕ
  d : ℕ
  power : groups.sum + groups.length = 2^d

def Period.ready (P : Period) (n g : ℕ) := atTurn P.d n g (code P.groups)

def Period.Moves (P : Period) (w v : List Bool) :=
  ∀ n g, Good w → Good v ∧ ∃ n' g', Reaches₁ step (P.ready n g w) (P.ready n' g' v)

def Period.Stops (P : Period) (w : List Bool) :=
  ∀ n g, Good w → Halts step (P.ready n g w)

variable {P : Period} {w v z : List Bool}

theorem Period.Moves.trans (h : P.Moves w v) (j : P.Moves v z) : P.Moves w z := by
  intro n g hw
  obtain ⟨hv,n',g',h₁⟩ := h n g hw
  obtain ⟨hz,n'',g'',h₂⟩ := j n' g' hv
  exact ⟨hz,_,_,h₁.trans h₂⟩

theorem Period.Moves.stops (h : P.Moves w v) (j : P.Stops v) : P.Stops w := by
  intro n g hw
  obtain ⟨hv,n',g',h₁⟩ := h n g hw
  exact halts_of_reaches h₁.to_reflTransGen (j _ _ hv)

theorem Reads.run (h : Reads ks xs ts) (hk : ks ≠ []) (w : List Bool) (hw : Good (xs ++ w))
    (d n g : ℕ) (cs : List Bool) (hc : (code ks).length + cs.length = 2^d) :
    Good (w ++ raw ts) ∧ ∃ n' g', Reaches₁ step (atTurn d n g (code ks ++ cs) (xs ++ w))
      (atTurn d n' g' (cs ++ code ks) (w ++ raw ts)) := by
  induction h generalizing n g w cs with
  | nil => contradiction
  | @cons x xs ts ks hx h ih =>
    rw [code_cons,length_append,commands_length] at hc
    rw [code_cons,append_assoc,append_assoc,raw_cons,← append_assoc w]
    rw [append_assoc] at hw
    obtain ⟨hv,ht⟩ := group hx hw d n g (code ks ++ cs) (by rw [length_append]; omega)
    rw [append_assoc,append_assoc xs] at ht
    rw [append_assoc] at hv
    by_cases hz : ks = []
    · subst ks
      cases h
      rw [raw_nil,append_nil,code,flatMap_nil,append_nil]
      exact ⟨hv,_,_,ht⟩
    · obtain ⟨hu,n',g',hr⟩ := ih hz _ hv (n+(x.length+1)) (g+x.length)
        (cs ++ commands x.length) (by rw [length_append,commands_length]; omega)
      rw [append_assoc] at hr
      exact ⟨hu,n',g',ht.trans hr⟩

theorem Period.nonempty (P : Period) : P.groups ≠ [] := by
  have hp := P.power
  have h := Nat.pow_pos (by decide : 0 < 2) (n := P.d)
  intro he
  rw [he,sum_nil,length_nil] at hp
  omega

theorem Period.consume (h : Reads P.groups xs ts) (w : List Bool) :
    P.Moves (xs ++ w) (w ++ raw ts) := by
  intro n g hw
  simpa only [ready,append_nil,nil_append] using h.run P.nonempty w hw P.d n g []
    (by rw [length_nil,Nat.add_zero,code_length,P.power])

theorem Reads.survive (h : Reads ks xs ts) (w : List Bool) (hw : Good w) (d n g : ℕ)
    (cs : List Bool) (hc : (code ks).length + cs.length = 2^d)
    (hn : ¬ Halts step (atTurn d n g (code ks ++ cs) w))
    (future z : List Bool) (he : w ++ raw ts ++ future = xs ++ z) :
    ∃ v, w ++ raw ts = xs ++ v ∧ Good v ∧
      ∃ n' g', ¬ Halts step (atTurn d n' g' (cs ++ code ks) v) := by
  induction h generalizing n g w cs z with
  | nil => exact ⟨w,by simp,hw,n,g,by simpa [code] using hn⟩
  | @cons x xs ts ks hx h ih =>
    rw [code_cons,length_append,commands_length] at hc
    rw [code_cons,append_assoc] at hn
    by_cases hshort : w.length < x.length
    · rw [commands, append_assoc] at hn
      exact False.elim (hn (shortage hw.1 _ _ _ _ _ (by simp; omega) hshort))
    have hcut := congrArg (take x.length) he
    rw [take_append_of_le_length (by rw [length_append]; omega),
      take_append_of_le_length (by omega),append_assoc,take_left] at hcut
    obtain ⟨u,rfl⟩ : x <+: w := prefix_iff_eq_take.mpr hcut.symm
    obtain ⟨hv,ht⟩ := group hx hw d n g (code ks ++ cs) (by rw [length_append]; omega)
    rw [append_assoc] at ht
    have hn' := mt (halts_of_reaches ht.to_reflTransGen) hn
    rw [raw_cons,append_assoc,append_assoc,append_assoc x] at he
    have hrest := append_cancel_left he
    rw [append_assoc,← append_assoc u,← append_assoc] at hrest
    obtain ⟨v,hv',hg,n',g',hs⟩ := ih _ hv _ _ _ (by rw [length_append,commands_length]; omega)
      hn' z hrest
    rw [raw_cons,code_cons,append_assoc,← append_assoc u,hv',← append_assoc cs]
    exact ⟨v,(append_assoc ..).symm,hg,n',g',hs⟩

theorem Period.survive (h : Reads P.groups xs ts) (hw : Good w) (n g : ℕ)
    (hn : ¬ Halts step (P.ready n g w))
    (future z : List Bool) (he : w ++ raw ts ++ future = xs ++ z) :
    ∃ v, w ++ raw ts = xs ++ v ∧ Good v ∧
      ∃ n' g', ¬ Halts step (P.ready n' g' v) := by
  apply h.survive w hw P.d n g [] (by rw [length_nil,Nat.add_zero,code_length,P.power]) _ future z he
  rwa [append_nil]

end UTMs.Binary13

module

public import UTMs.Binary13.Sampling

/-!
# Joining consecutive reads

The unread prefix at the next boundary has odd zero parity and length
three plus a known displacement. The actual bits are immaterial when
the first sample lies beyond that prefix.
-/

@[expose] public section

namespace UTMs.Binary13

open List

def Lag (k : ℕ) (u : List Bool) := u.length = k+3 ∧ zeros u = true

def Period.Feeds (P : Period) (x y : List Bool) := ∀ w, P.Moves (x ++ w) (w ++ y)

def Period.Flow (P : Period) (k : ℕ) (x : List Bool) (l : ℕ) (y : List Bool) :=
  ∀ a, Lag k a → ∃ u b, a ++ x = u ++ b ∧ Lag l b ∧ P.Feeds u y

def Period.Row (P : Period) (k : ℕ) (x : List Bool) (l : ℕ) (y : List Bool) :=
  ∀ a, Lag k a → ∃ b, Lag l b ∧ P.Moves (a ++ x) (b ++ y)

variable {P : Period} {x y x' y' z : List Bool} {k l m : ℕ}

theorem Reads.feeds (h : Reads P.groups x y) : P.Feeds x (raw y) :=
  Period.consume h

theorem Period.Feeds.append (h : P.Feeds x y) (g : P.Feeds x' y') :
    P.Feeds (x ++ x') (y ++ y') := by
  intro w
  rw [append_assoc,← append_assoc w]
  have h₁ := h (x' ++ w)
  rw [append_assoc x'] at h₁
  exact h₁.trans (g _)

theorem Period.Flow.append (h : P.Flow k x l y) (g : P.Flow l x' m y') :
    P.Flow k (x ++ x') m (y ++ y') := by
  intro a ha
  obtain ⟨u,b,he,hb,hf⟩ := h a ha
  obtain ⟨v,c,he',hc,hg⟩ := g b hb
  refine ⟨u ++ v,c,?_,hc,hf.append hg⟩
  rw [← append_assoc,he,append_assoc,he',append_assoc]

theorem Period.Flow.row (h : P.Flow k x l y) : P.Row k x l y := by
  intro a ha
  obtain ⟨u,b,he,hb,hf⟩ := h a ha
  exact ⟨b,hb,by rw [he]; exact hf _⟩

theorem Period.Row.trans (h : P.Row k x l y) (g : P.Row l y m z) : P.Row k x m z := by
  intro a ha
  obtain ⟨b,hb,ht⟩ := h a ha
  obtain ⟨c,hc,hu⟩ := g b hb
  exact ⟨c,hc,ht.trans hu⟩

def Period.Ends (P : Period) (k : ℕ) (x : List Bool) := ∀ a, Lag k a → P.Stops (a ++ x)

theorem Period.Row.ends (h : P.Row k x l y) (g : P.Ends l y) : P.Ends k x := by
  intro a ha
  obtain ⟨b,hb,ht⟩ := h a ha
  exact ht.stops (g _ hb)

theorem zeros_of_split {a b u : List Bool} (ha : zeros a = true) (hx : zeros x = false)
    (hb : zeros b = true) (he : a ++ x = u ++ b) : zeros u = false := by
  have hh := congrArg zeros he
  rw [zeros_append,zeros_append,ha,hx,hb] at hh
  simpa using hh.symm

theorem split_length {a b u : List Bool} (he : a ++ x = u ++ b) (ha : Lag k a) (hb : Lag l b)
    {L : ℕ} (hs : k + x.length = L + l) : u.length = L := by
  have hh := congrArg List.length he
  rw [length_append,length_append,ha.1,hb.1] at hh
  omega

theorem Probes.window {m L : ℕ} {p : Probes m L} {a b u : List Bool}
    (hm : 0 < m) (he : a ++ x = u ++ b) (ha : Lag k a) (hb : Lag l b)
    (hs : k + x.length = L + l) (hx : zeros x = false)
    (hy : y.length = m) (hz : zeros (raw y) = false)
    (hc : ∀ i, i+1 < m → phase (a ++ x) (p.cut i) = signature y (i+1)) :
    Reads p.groups u y := by
  have hu := split_length he ha hb hs
  apply p.reads hm u y hu hy ((zeros_of_split ha.2 hx hb.2 he).trans hz.symm)
  intro i hi
  have h := hc i hi
  rwa [he,phase_left _ _ (by rw [hu]; exact (p.bound i (by omega)).le)] at h

theorem phase_lag {a : List Bool} (ha : Lag k a) (x : List Bool) {i j : ℕ}
    (he : i = k+3+j) : phase (a ++ x) i = !phase x j := by
  rw [he,← ha.1,phase_right,ha.2,Bool.true_xor]

theorem phase_drop (x : List Bool) (i j : ℕ) :
    phase x (i+j) = (phase x i ^^ phase (x.drop i) j) := by
  rw [phase,take_add,zeros_append]; rfl

theorem lag_of_drop {i : ℕ} (hl : x.length = i+(k+3)) (hp : phase x i = true)
    (hz : zeros x = false) : Lag k (x.drop i) := by
  refine ⟨by rw [length_drop,hl]; omega,?_⟩
  have hh := zeros_append (x.take i) (x.drop i)
  rw [take_append_drop,hz,← phase,hp] at hh
  simpa using hh.symm

end UTMs.Binary13

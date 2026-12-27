module

public import UTMs.Binary13.Answers

/-!
# Realizing an arbitrary finite row rule

The concrete cuts determine the deletion lengths in the cyclic
binary program. The proof covers steady reads, both displacements,
a train of growers and an arbitrarily long row of drain packets.
-/

@[expose] public section

namespace UTMs.Binary13

namespace Address

open Site

variable {S : Scale} {A E : Type} (K : Address S A E) (f : Rule A E)

noncomputable def cycle := (Site.probes K f).period S.tokens S.d S.cost

theorem grow_match (k : ℕ) (hk : k < 2*S.r+1) :
    Match (probes K f) S.U (2*S.r+1) S.r k (raw (K.packet f .grow))
      (K.packet f (released S k)) := by
  refine ⟨K.length f _,K.even f _,?_⟩
  intro i hi
  let s := Site.select S i
  have hh : s.slot < 2*S.r+1 := by
    have := s.bounds
    unfold Scale.interior at *; omega
  refine ⟨s.slot,s.within K f,s.bounds.1.le,hh,s.low K f,rfl,?_⟩
  have ht := s.hit K f _ (s.grow K f k hk)
  rw [show s.idx = i from selected (by omega)] at ht
  rw [← ht,Site.within,Scale.U]
  congr 2
  ring

theorem drain_match (k : ℕ) (hk : k < 2*S.r-1) :
    Match (probes K f) S.U (2*S.r-1) 0 k (raw (K.packet f .drain))
      (K.packet f .drain) := by
  refine ⟨K.length f _,K.even f _,?_⟩
  intro i hi
  let s := Site.select S i
  have hh : s.slot < 2*S.r-1 := by
    have := s.bounds
    unfold Scale.interior at *; omega
  refine ⟨s.slot,s.within K f,Nat.zero_le _,hh,s.low K f,rfl,?_⟩
  have ht := s.hit K f _ (s.drain K f _ (wrap_lt hk hh))
  rw [show s.idx = i from selected (by omega)] at ht
  rw [← ht,Site.within,Scale.U]
  congr 2
  ring

theorem train : Train (K.cycle f) S.r S.U (raw (K.packet f .grow))
    (raw (K.packet f (plain .blank))) (raw (K.packet f (plain .pad))) := by
  refine Train.make (p := Site.probes K f) S.tokens S.cost S.pos (K.g_reel f) ?_ ?_
  · intro k hk
    simpa only [Scale.L,released,show k ≠ 2*S.r by omega,↓reduceIte] using K.grow_match f k (by omega)
  · simpa only [Scale.L,released,↓reduceIte] using K.grow_match f (2*S.r) (by omega)

theorem finish_drain {m L d N U : ℕ} {p : Probes m L} {x : List Bool}
    (hm : 0 < m) (hd : L+m = 2^d) (hn : 0 < N) (hl : L = (N+1)*U)
    (R : Reel U N (raw x)) (h : ∀ k, k < N → Match p U N 0 k (raw x) x) :
    Drain (p.period hm d hd) N U x := by
  subst L
  exact Drain.make hm hd hn R h

theorem halt : Drain (K.cycle f) (2*S.r-1) S.U (K.packet f .drain) := by
  have := S.large
  have he : 2*S.r-1+1 = 2*S.r := by omega
  exact finish_drain S.tokens S.cost (by omega) (by rw [he]; rfl)
    (K.d_reel f) (K.drain_match f)

noncomputable def build : Device f where
  period := K.cycle f
  r := S.r
  U := S.U
  fine e := 14*K.fine e
  neutral := by rw [K.neutral,Nat.mul_zero]
  word x := raw (K.packet f x)
  valid x := raw_valid _
  even x := K.even f x
  shift x b e e' := by
    rw [← K.origin,← K.origin]
    exact K.single f x b e e e' e' (Nat.add_comm ..) (Site.ordinary K f x b e e e')
  steady x b e := by
    rw [← K.origin]
    exact K.single f x b e none none e rfl (Site.ordinary K f x b e none none)
  grow := K.train f
  stop := (K.halt f).stops

end Address

theorem realizable {A E : Type} [Fintype A] [Fintype E] (f : Rule A E) : Nonempty (Device f) := by
  obtain ⟨_,⟨K⟩⟩ := Address.exists_scale A E
  exact ⟨K.build f⟩

end UTMs.Binary13

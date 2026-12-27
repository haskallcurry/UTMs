module

public import UTMs.Binary13.Packet

/-!
# Repeated growth and drain packets

All slots of these two packets supply the same clean region.
The drain has the same answers at every alignment. The grower
changes its answers only when a whole new packet is available.
-/

@[expose] public section

namespace UTMs.Binary13.Address

open List

variable {S : Scale} {A E : Type} (K : Address S A E) (f : Rule A E) {s t : ℕ}

theorem g_paint {v : Bool} (hs : s < 2*S.r+1) (ht : S.Zone t)
    (hi : K.mark f s t = v) (ho : s = 0 ∨ S.interior < s → v = false) :
    Paint (K.packet f .grow) (s*S.u+t) v := by
  by_cases hz : s = 0
  · rw [ho (.inl hz)]
    exact ((S.gFront_band s t (by omega) ht).left _).left _
  by_cases hx : S.interior < s
  · rw [ho (.inr hx)]
    apply K.exterior f .grow s t 0 115 Scale.clear S.gBack_band rfl (by omega) hx _ ht
    unfold Scale.interior; omega
  rw [← hi]
  apply (K.inside f .grow (by omega : 1 ≤ s) (by omega) ht.upper).cast
  have := slot_le (U := S.u) (show 1 ≤ s by omega)
  rw [start,Nat.sub_mul,Nat.one_mul]
  rw [Nat.one_mul] at this
  omega

theorem d_paint {v : Bool} (hs : s < 2*S.r-1) (ht : S.Zone t)
    (hi : K.mark f s (t-1800) = v) (ho : S.stamp t = v) :
    Paint (K.packet f .drain) (s*S.u+t) v := by
  have := S.wide
  by_cases hz : s = 0
  · rw [← ho]
    exact ((S.dFront_band s t (by omega) ht).left _).left _
  by_cases hx : S.interior < s
  · rw [← ho]
    apply K.exterior f .drain s t 1800 113 S.stamp S.dBack_band rfl (by omega) hx _ ht
    unfold Scale.interior; omega
  rw [← hi]
  have h₁ := ht.lower
  have h₂ := ht.upper
  apply (K.inside f .drain (by omega : 1 ≤ s) (by omega) (by omega : t-1800 < S.u)).cast
  have := slot_le (U := S.u) (show 1 ≤ s by omega)
  rw [start,Nat.sub_mul,Nat.one_mul]
  rw [Nat.one_mul] at this
  omega

theorem g_clean (hs : s < 2*S.r+1) (hl : 12*S.w ≤ t) (ht : t < S.u) :
    Paint (K.packet f .grow) (s*S.u+t) false :=
  K.g_paint f hs (.inr ⟨hl,ht⟩) (K.clear f s (by omega)) (fun _ => rfl)

theorem d_clean (hs : s < 2*S.r-1) (hl : 12*S.w ≤ t) (ht : t < S.u) :
    Paint (K.packet f .drain) (s*S.u+t) false := by
  have := S.wide
  exact K.d_paint f hs (.inr ⟨hl,ht⟩) (K.clear f s (by omega)) (Scale.stamp_off (by omega))

theorem g_query (q : Query S) (hs : s < 2*S.r+1) :
    Paint (K.packet f .grow) (s*S.u+q.pos K) (if s = q.slot+1 then q.flip K else false) := by
  apply K.g_paint f hs (q.zone K) (K.grow f s q)
  intro h
  have := q.early
  split <;> first | omega | rfl

theorem d_query (q : Query S) (hs : s < 2*S.r-1) :
    Paint (K.packet f .drain) (s*S.u+q.pos K) (q.down K) :=
  K.d_paint f hs (q.zone K) (K.drain f s q) (q.stamp K)

theorem reel_of_clean {x : List Bool} {N : ℕ} (h : (raw x).length = N*S.U)
    (hz : zeros (raw x) = false)
    (hc : ∀ s t, s < N → 12*S.w ≤ t → t < S.u → Paint x (s*S.u+t) false) :
    Reel S.U N (raw x) := by
  refine ⟨S.wideU,h,hz,?_⟩
  intro i hi hu
  have := S.wide
  have hh := (hc (i-1) (S.u-1) (by omega) (by unfold Scale.u; omega)
    (by unfold Scale.u; omega)).fence
  have he : i*S.U = 14*((i-1)*S.u+(S.u-1)+1) := by
    have := slot_le (U := S.u) hi
    rw [Nat.one_mul] at this
    rw [Scale.U,mul_left_comm,Nat.sub_mul,Nat.one_mul]
    have := show 0 < S.u by unfold Scale.u; omega
    congr 1; omega
  rwa [he]

theorem scale_eq (S : Scale) : S.interior*S.u+115*S.u = 2*S.r*S.u := by
  rw [← Nat.add_mul,show S.interior+115 = 2*S.r by
    have := S.large; unfold Scale.interior; omega]

theorem g_len (S : Scale) :
    14*(S.u+S.interior*S.u+115*S.u) = (2*S.r+1)*S.U := by
  unfold Scale.U
  have := scale_eq S
  linarith

theorem d_len (S : Scale) :
    14*(S.u+1800+S.interior*S.u+(113*S.u-1800)) = (2*S.r-1)*S.U := by
  rw [Scale.U,mul_left_comm (2*S.r-1) 14,Nat.sub_mul,Nat.one_mul]
  have hu : 1800 ≤ S.u := by have := S.wide; unfold Scale.u; omega
  have := scale_eq S
  apply congrArg (14*·); omega

theorem g_reel : Reel S.U (2*S.r+1) (raw (K.packet f .grow)) := by
  refine reel_of_clean (S := S) (x := K.packet f .grow) ((K.shape f .grow).bits.trans ?_) (K.even f .grow) (fun s t => K.g_clean f (s := s) (t := t))
  exact g_len S

theorem d_reel : Reel S.U (2*S.r-1) (raw (K.packet f .drain)) := by
  refine reel_of_clean (S := S) (x := K.packet f .drain) ((K.shape f .drain).bits.trans ?_) (K.even f .drain) (fun s t => K.d_clean f (s := s) (t := t))
  exact d_len S

end UTMs.Binary13.Address

module

public import UTMs.Binary13.Marks

/-!
# Complete packets

A single array of four-token blocks sits between two control fields.
It reproduces itself without needing to address its own lookup marks.
-/

@[expose] public section

namespace UTMs.Binary13.Address

open List

variable {S : Scale} {A E : Type} (K : Address S A E) (f : Rule A E)

noncomputable def ink (i : ℕ) := K.mark f (i/S.u+1) (i%S.u)

noncomputable def body := strip (S.interior*S.u) (K.ink f)

noncomputable def packet (x : Cell A E) := K.pre x ++ K.body f ++ K.post x

theorem body_shape : Shape (K.body f) (S.interior*S.u) (S.interior*S.u) := strip_shape _ _

theorem shape (x : Cell A E) :
    Shape (K.packet f x) (K.start x + S.interior*S.u + K.finish x) (2*S.r*S.u+64*S.w) := by
  apply (((K.pre_shape x).append (K.body_shape f)).append (K.post_shape x)).cast rfl
  have hh : S.interior+115 = 2*S.r := by unfold Scale.interior; have := S.large; omega
  have he := congrArg (· * S.u) hh
  rw [Nat.add_mul] at he
  omega

theorem length (x : Cell A E) : (K.packet f x).length = S.m := (K.shape f x).count

theorem even (x : Cell A E) : zeros (raw (K.packet f x)) = false := (K.shape f x).even

theorem sig_pre (x : Cell A E) {j : ℕ} (hj : j < S.front) :
    signature (K.packet f x) (j+1) = K.bit false j x := by
  rw [packet,append_assoc,sig_left _ _ (by rw [(K.pre_shape x).count]; exact hj)]
  rfl

theorem sig_body (x : Cell A E) {j : ℕ} (hj : j < S.middle) :
    signature (K.packet f x) (S.front+j+1) = signature (K.body f) (j+1) := by
  rw [packet,append_assoc,Nat.add_assoc,Scale.front,(K.pre_shape x).skip,
    sig_left _ _ (by rw [(K.body_shape f).count]; exact hj)]

theorem sig_post (x : Cell A E) (j : ℕ) :
    signature (K.packet f x) (S.front+S.middle+j+1) = K.bit true j x := by
  rw [packet,append_assoc,Nat.add_assoc,Nat.add_assoc,Scale.front,(K.pre_shape x).skip,
    Scale.middle,(K.body_shape f).skip]
  rfl

theorem ink_eq {s t : ℕ} (hs : 1 ≤ s) (ht : t < S.u) :
    K.ink f ((s-1)*S.u+t) = K.mark f s t := by
  unfold ink
  rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt ht,Nat.mul_comm (s-1),
    Nat.mul_add_div (by omega),Nat.div_eq_of_lt ht,Nat.add_zero,Nat.sub_add_cancel hs]

theorem ink_align {i : ℕ} (h : K.ink f i = true) : i%3 = 2 := by
  have hm := (K.mark_bounds f h).2
  have he := Nat.div_add_mod i S.u
  have hu : S.u*(i/S.u)%3 = 0 := by
    rw [Nat.mul_mod,show S.u%3 = 0 by unfold Scale.u; omega,Nat.zero_mul]
  conv_lhs => rw [← he,Nat.add_mod,hm,hu]

theorem inside (x : Cell A E) {s t : ℕ} (hs : 1 ≤ s) (hu : s ≤ S.interior) (ht : t < S.u) :
    Paint (K.packet f x) (K.start x+((s-1)*S.u+t)) (K.mark f s t) := by
  have hi : (s-1)*S.u+t < S.interior*S.u := by
    have := slot_lt (U := S.u) (j := 0) (show s-1 < S.interior by omega) ht
    omega
  have hp := strip_paint (K.ink f) hi
  rw [K.ink_eq f hs ht] at hp
  exact (hp.right (K.pre_shape x)).left _

theorem exterior (x : Cell A E) (s t d k : ℕ) (g : ℕ → Bool)
    (hb : S.Band (K.post x) k d g) (ha : K.start x = S.u+d)
    (hd : d ≤ S.w) (hs : S.interior < s) (hu : s < S.interior+1+k) (ht : S.Zone t) :
    Paint (K.packet f x) (s*S.u+t) (g t) := by
  have hp := hb (s-(S.interior+1)) t (by omega) ht
  apply (hp.right ((K.pre_shape x).append (K.body_shape f))).cast
  have := slot_le (U := S.u) hs
  rw [Nat.succ_mul] at this
  have := ht.lower
  rw [ha,Nat.sub_mul,Nat.succ_mul]
  omega

end UTMs.Binary13.Address

module

public import UTMs.Binary13.Travel

/-!
# Shutdown

A pulse between the first and last markers reaches every ordinary
packet, including spare packets. All are replaced by drain packets.
-/

@[expose] public section

namespace UTMs.Binary13.Plan

open List

variable {σ α : Type} {P : Plan σ α} (D : P.Hardware)

def Off (xs : Line σ α) :=
  ∃ ys n, Cross D false xs false ys ∧
    Across D false (some .stop) ys false (some .stop) (replicate n .drain)

theorem Off.append {D : P.Hardware} {xs zs : Line σ α} (h : Off D xs) (g : Off D zs) :
    Off D (xs ++ zs) := by
  obtain ⟨ys,n,h₁,h₂⟩ := h
  obtain ⟨ws,m,g₁,g₂⟩ := g
  exact ⟨_,n+m,h₁.append g₁,by rw [replicate_add]; exact h₂.append g₂⟩

theorem off_nil : Off D [] := ⟨[],0,Across.nil,Across.nil⟩

theorem off_blanks (n : ℕ) : Off D (train n false) :=
  ⟨_,n,blanks D _ n,Across.many D false (some .stop) .blank n⟩

theorem off_pads (n : ℕ) : Off D (spare n) :=
  ⟨_,n,pads D _ n,Across.many D false (some .stop) .pad n⟩

theorem off_buffer (bs : List Bool) : Off D (buffer bs) := by
  induction bs with
  | nil => exact off_nil D
  | cons b bs ih =>
    have h : Off D [plain (temp b)] :=
      ⟨_,1,Across.normal (temp b) false none,
        Across.normal (D := D) (temp b) false (some .stop)⟩
    exact h.append ih

variable {s : σ}

theorem off_point (h : P.order s = .halt) (l : Role α) (hl : finish l = (put .done l : Tile σ α)) :
    Off D [put (.start s) l] := by
  have hp := point D false (.start s) l
  simp only [control,h,hl] at hp
  exact ⟨_,1,hp,Across.normal (D := D) (mark .done l) false (some .stop)⟩

theorem off_rack (h : P.order s = .halt) (xs : Storage α) : Off D (rack D.r (.start s) xs) := by
  induction xs with
  | nil => exact off_nil D
  | cons x xs ih =>
    have hi := ((off_blanks D D.r).append (off_pads D x.2)).append (off_point D h (.right x.1) rfl)
    exact ((off_point D h (.left x.1) rfl).append hi).append ih

theorem off_bay (h : P.order s = .halt) (bs : List Bool) : Off D (bay D.r (.start s) bs) :=
  (off_point D h .gate rfl).append (((off_blanks D (2*D.r)).append
    (off_buffer D bs)).append (off_point D h .endcap rfl))

theorem stop (h : P.order s = .halt) (bs : List Bool) (xs : List α) : Ends D s bs xs := by
  intro k vs _
  have hi := (((off_blanks D D.r).append (off_pads D k)).append (off_point D h .corner rfl))
  obtain ⟨ys,n,h₁,h₂⟩ := (hi.append (off_bay D h bs)).append (off_rack D h vs)
  have hl := point D false (.start s) .head
  have hr := point D false (.start s) .tail
  simp only [control,h,finish] at hl hr
  have ha := Across.row ((hl.append h₁).append hr) (by simp)
  have hb := Across.row (((Across.shift (D := D) (mark .done .head) false none
    (some .stop)).append h₂).append
    (Across.shift (D := D) (mark .done .tail) false (some .stop) none)) (by simp)
  rw [D.zero] at ha hb
  have hc := ha.trans hb
  change D.period.Row 0 _ 0 (D.write (([.drain] ++ replicate n .drain) ++ [.drain])) at hc
  rw [show ([Cell.drain] ++ replicate n Cell.drain ++ [Cell.drain] : Line σ α) =
      replicate (n+2) .drain by rw [replicate_succ' (n := n+1),replicate_succ]; rfl,
    D.write_replicate] at hc
  have hh := hc.ends (D.stop _)
  simpa only [layout,line,idle,bar,singleton_append,cons_append,append_assoc] using! hh

end UTMs.Binary13.Plan

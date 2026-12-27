module

public import UTMs.Binary13.Travel

/-!
# Exclusive prefix parity and broadcast

Three passes send the signals. One pass then reads the total at
every record. Two more passes use the header to cancel it.
-/

@[expose] public section

namespace UTMs.Binary13.Plan

open List Binary14

variable {σ α : Type} {P : Plan σ α} (D : P.Hardware)
  (h : ℕ) (s : σ) (bs : List Bool) (xs : Storage α)

def scanLine (r h : ℕ) (p : Phase σ α) (bs : List Bool) (ys : Line σ α) :=
  line (idle r h p .head .corner) (bay r p bs) ys (put p .tail)

def resetLine (r : ℕ) (p : Phase σ α) (bs : List Bool) (xs : Storage α) (u : Line σ α) :=
  line u (bay r p bs) (rack r p xs) (put p .tail)

theorem ask (ho : P.order s = .scan) :
    Travel D false (layout D.r h s bs xs) false
      (scanLine D.r h (.link s) bs (P.armed D.r s xs)) := by
  have hh := rigid D false D.r h (.start s) .head .corner
  have ht := point D false (.start s) .tail
  have hg := bay_same D false (.start s) (.link s) bs
    (by simp only [control,ho,arm]) (by simp only [control,ho,arm])
  simp only [control,ho,arm] at hh ht
  exact travel hh hg (rack_arm D s ho xs) ht

theorem activate :
    Travel D false (scanLine D.r h (.link s) bs (P.armed D.r s xs)) false
      (scanLine D.r h (.sense s) bs (P.active D.r s xs)) :=
  travel (rigid D false D.r h (.link s) .head .corner)
    (bay_same D false (.link s) (.sense s) bs rfl rfl)
    (rack_activate D s xs) (point D false (.link s) .tail)

theorem sense :
    let v := Parity.scan (P.signal s) false (values xs)
    ∃ ys, values ys = v.2 ∧
      Travel D false (scanLine D.r h (.sense s) bs (P.active D.r s xs)) v.1
        (scanLine D.r h (.update s false) bs (notes D.r s ys)) := by
  obtain ⟨ys,hy,hg⟩ := rack_read D s false xs
  exact ⟨ys,hy,travel (rigid D false D.r h (.sense s) .head .corner)
    (bay_same D false (.sense s) (.update s false) bs rfl rfl)
    hg (point D _ (.sense s) .tail)⟩

theorem returnBit (b : Bool) (ys : Storage (α × Bool)) :
    let t := P.next s b
    Travel D b (scanLine D.r h (.update s false) bs (notes D.r s ys)) b
      (resetLine D.r (.fix t) bs (P.revise s b ys) (live D.r h (.fix t) .head .corner b)) :=
  travel (rigid D b D.r h (.update s false) .head .corner)
    (bay_same D b (.update s false) (.fix (P.next s b)) bs rfl rfl)
    (rack_update D s b ys) (point D b (.update s false) .tail)

theorem undo (b : Bool) :
    Travel D b (resetLine D.r (.fix s) bs xs (live D.r h (.fix s) .head .corner b)) b
      (resetLine D.r (.settle s) bs xs (ready D.r h (.settle s) .head .corner b)) :=
  travel (charged D b b D.r h (.fix s) .head .corner)
    (bay_same D b (.fix s) (.settle s) bs rfl rfl)
    (rack_same D b (.fix s) (.settle s) xs (fun _ => rfl) (fun _ => rfl))
    (point D b (.fix s) .tail)

theorem cancel (b : Bool) :
    Travel D b (resetLine D.r (.settle s) bs xs (ready D.r h (.settle s) .head .corner b))
      false (layout D.r ((b && b).toNat+h) s bs xs) := by
  have hh := carry D b b h (.settle s) .head .corner
  rw [Bool.xor_self] at hh
  exact travel hh (bay_same D false (.settle s) (.start s) bs rfl rfl)
    (rack_same D false (.settle s) (.start s) xs (fun _ => rfl) (fun _ => rfl))
    (point D false (.settle s) .tail)

theorem scan (zs : List α) (ho : P.order s = .scan) :
    let v := Parity.scan (P.signal s) false zs
    Runs D s bs zs (P.next s v.1) bs (v.2.map (P.result s v.1)) := by
  intro v h xs hv
  subst zs
  obtain ⟨ys,hy,hg⟩ := sense D h s bs xs
  have h₁ := (ask D h s bs xs ho).trans (activate D h s bs xs)
  have h₂ := (h₁.trans hg).trans (returnBit D h s bs v.1 ys)
  have h₃ := (undo D h (P.next s v.1) bs (P.revise s v.1 ys) v.1).trans
    (cancel D h (P.next s v.1) bs (P.revise s v.1 ys) v.1)
  exact ⟨_,_,by rw [revised,hy],h₂.trans h₃⟩

end UTMs.Binary13.Plan

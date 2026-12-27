module

public import UTMs.Binary13.Travel

/-!
# Four passes per insertion into the reserve

The controller can add a temporary packet or seal a complete record.
In both cases the already stored records keep their letters and spares.
-/

@[expose] public section

namespace UTMs.Binary13.Plan

open List

variable {σ α : Type} {P : Plan σ α} (D : P.Hardware)
  (h : ℕ) (s t : σ) (bs : List Bool) (xs : Storage α) (j : Job α)

def factoryLine (r h : ℕ) (p : Phase σ α) (v : Line σ α) (xs : Storage α) :=
  line (idle r h p .head .corner) v (rack r p xs) (put p .tail)

theorem power (ho : P.order s = .make j t) :
    Travel D false (layout D.r h s bs xs) false
      (factoryLine D.r h (.ignite j t) (powered D.r (.ignite j t) bs) xs) := by
  have hh := rigid D false D.r h (.start s) .head .corner
  have ht := point D false (.start s) .tail
  have hr := rack_same D false (.start s) (.ignite j t) xs
    (by intro; simp only [control,ho,openGate]) (by intro; simp only [control,ho,openGate])
  simp only [control,ho,openGate] at hh ht
  exact travel hh (open_bay D s j t bs ho) hr ht

theorem fire :
    Travel D false (factoryLine D.r h (.ignite j t) (powered D.r (.ignite j t) bs) xs) false
      (factoryLine D.r h (.produce j t) (growing D.r (.produce j t) bs) xs) :=
  travel (rigid D false D.r h (.ignite j t) .head .corner) (fire_bay D j t bs)
    (rack_same D false (.ignite j t) (.produce j t) xs (fun _ => rfl) (fun _ => rfl))
    (point D false (.ignite j t) .tail)

theorem grow :
    Travel D false (factoryLine D.r h (.produce j t) (growing D.r (.produce j t) bs) xs) false
      (factoryLine D.r h (.fill j t) (released D.r j t bs) xs) :=
  travel (rigid D false D.r h (.produce j t) .head .corner) (release D j t bs)
    (rack_same D false (.produce j t) (.fill j t) xs (fun _ => rfl) (fun _ => rfl))
    (point D false (.produce j t) .tail)

theorem prepare (ho : P.order s = .make j t) :
    Travel D false (layout D.r h s bs xs) false
      (factoryLine D.r h (.fill j t) (released D.r j t bs) xs) :=
  ((power D h s t bs xs j ho).trans (fire D h t bs xs j)).trans (grow D h t bs xs j)

theorem extend (a : Bool) :
    Travel D false (factoryLine D.r h (.fill (.add a) t) (released D.r (.add a) t bs) xs)
      false (layout D.r h t (a::bs) xs) :=
  travel (rigid D false D.r h (.fill (.add a) t) .head .corner) (add D a t bs)
    (rack_same D false (.fill (.add a) t) (.start t) xs (fun _ => rfl) (fun _ => rfl))
    (point D false (.fill (.add a) t) .tail)

theorem insert (x : α) :
    Travel D false (factoryLine D.r h (.fill (.seal x) t)
      (released D.r (.seal x) t (full D.r)) xs) false (layout D.r h t [] ((x,0)::xs)) := by
  let p := Phase.fill (.seal x) t
  have hh := rigid D false D.r h p .head .corner
  have hr := rack_same D false p (.start t) xs (fun _ => rfl) (fun _ => rfl)
  have he := travel hh (close D x t) hr (point D false p .tail)
  simp only [line,append_assoc] at he
  simpa only [layout,factoryLine,line,rack,flatMap_cons,append_assoc,idle,bar] using! he

theorem append_temp (vs : List α) (b : Bool) (ho : P.order s = .make (.add b) t) :
    Runs D s bs vs t (b::bs) vs := by
  intro h xs hv
  exact ⟨h,xs,hv,(prepare D h s t bs xs _ ho).trans (extend D h t bs xs b)⟩

theorem push (vs : List α) (x : α) (ho : P.order s = .make (.seal x) t) :
    Runs D s (full D.r) vs t [] (x::vs) := by
  intro h xs hv
  exact ⟨h,(x,0)::xs,congrArg (x :: ·) hv,(prepare D h s t _ xs _ ho).trans
    (insert D h t xs x)⟩

end UTMs.Binary13.Plan

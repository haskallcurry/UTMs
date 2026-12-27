module

public import UTMs.Binary13.Records

/-!
# Inserting a record

Each use of the growth reserve releases one packet just after it.
First release r temporary blanks and then a temporary left end.
The last release replaces the endcap. The old one becomes the right
end of the new record.
-/

@[expose] public section

namespace UTMs.Binary13.Plan

open List

variable {σ α : Type} {P : Plan σ α}

def buffer (bs : List Bool) : Line σ α := bs.map (fun b => plain (temp b))

def bay (n : ℕ) (p : Phase σ α) (bs : List Bool) : Line σ α :=
  put p .gate :: (train (2*n) false ++ buffer bs ++ [put p .endcap])

def powered (n : ℕ) (p : Phase σ α) (bs : List Bool) : Line σ α :=
  beginAt (some .boost) p .gate ::
    (train (2*n) false ++ buffer bs ++ [endAt (some .boost) p .endcap])

def growing (n : ℕ) (p : Phase σ α) (bs : List Bool) : Line σ α :=
  put p .gate :: (train (2*n) true ++ buffer bs ++ [put p .endcap])

def released (n : ℕ) (j : Job α) (s : σ) (bs : List Bool) : Line σ α :=
  let e := some (Pulse.make j s)
  beginAt e (.fill j s) .gate :: (train (2*n) false ++ [plain .pad] ++
    buffer bs ++ [endAt e (.fill j s) .endcap])

def full (r : ℕ) := true :: replicate r false

variable (D : P.Hardware)

theorem buffer_same (b : Bool) (e : Wire σ α) (bs : List Bool)
    (h : ∀ a, P.rule (temp a) b e = plain (temp a)) :
    Across D b e (buffer bs) b e (buffer bs) := by
  induction bs with
  | nil => exact .nil
  | cons a bs ih =>
    have hp := Across.normal (D := D) (temp a) b e
    rw [h] at hp
    exact hp.append ih

theorem bay_same (b : Bool) (p q : Phase σ α) (bs : List Bool)
    (hl : P.control p .gate b = put q .gate)
    (hr : P.control p .endcap b = put q .endcap) :
    Cross D b (bay D.r p bs) b (bay D.r q bs) := by
  have ht := point D b p .gate
  have hu := point D b p .endcap
  rw [hl] at ht
  rw [hr] at hu
  exact ht.append (((blanks D b (2*D.r)).append (buffer_same D b none bs (fun _ => rfl))).append hu)

theorem open_bay (s : σ) (j : Job α) (s' : σ) (bs : List Bool)
    (h : P.order s = .make j s') :
    Cross D false (bay D.r (.start s) bs) false (powered D.r (.ignite j s') bs) := by
  have ht := point D false (.start s) .gate
  have hu := point D false (.start s) .endcap
  simp only [control,h,openGate] at ht hu
  exact ht.append (((blanks D _ (2*D.r)).append
    (buffer_same D _ none bs (fun _ => rfl))).append hu)

theorem fire_bay (j : Job α) (s : σ) (bs : List Bool) :
    Cross D false (powered D.r (.ignite j s) bs) false (growing D.r (.produce j s) bs) := by
  have ht := Across.many D false (some .boost) .blank (2*D.r)
  have hp := buffer_same D false (some .boost) bs (fun _ => rfl)
  exact Across.append (Across.shift (D := D) (mark (.ignite j s) .gate) false none (some .boost))
    ((ht.append hp).append (Across.shift (D := D) (mark (.ignite j s) .endcap) false (some .boost) none))

theorem release (j : Job α) (s : σ) (bs : List Bool) :
    Cross D false (growing D.r (.produce j s) bs) false (released D.r j s bs) := by
  have h := (Across.whole D).append (buffer_same D false none bs (fun _ => rfl))
  exact Across.append (point D false (.produce j s) .gate)
    (h.append (point D false (.produce j s) .endcap))

theorem add (a : Bool) (s : σ) (bs : List Bool) :
    Cross D false (released D.r (.add a) s bs) false (bay D.r (.start s) (a::bs)) := by
  let e : Wire σ α := some (.make (.add a) s)
  let p : Phase σ α := .fill (.add a) s
  have h := (Across.many D false e .blank (2*D.r)).append (Across.normal .pad false e)
  have g := h.append (buffer_same D false e bs (fun _ => rfl))
  have v := Across.append (Across.shift (mark p .gate) false none e)
    (g.append (Across.shift (mark p .endcap) false e none))
  simp only [append_assoc,singleton_append] at v
  simpa only [bay,buffer,map_cons,append_assoc,cons_append,released] using! v

theorem close (x : α) (s : σ) :
    Cross D false (released D.r (.seal x) s (full D.r)) false
      (bay D.r (.start s) [] ++ idle D.r 0 (.start s) (.left x) (.right x)) := by
  let e : Wire σ α := some (.make (.seal x) s)
  let p : Phase σ α := .fill (.seal x) s
  have h := (Across.many D false e .blank (2*D.r)).append (Across.normal .pad false e)
  have g := h.append ((Across.normal (temp true) false e).append
    (Across.many D false e (temp false) D.r))
  have v := Across.append (Across.shift (mark p .gate) false none e)
    (g.append (Across.shift (mark p .endcap) false e none))
  simp only [append_assoc,singleton_append] at v
  simpa only [bay,buffer,map_cons,map_nil,map_replicate,append_assoc,cons_append,
    singleton_append,append_nil,full,released,idle,bar,spare,replicate_zero] using! v

end UTMs.Binary13.Plan

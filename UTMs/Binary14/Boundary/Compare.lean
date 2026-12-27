module

public import UTMs.Binary14.Boundary.Sweep
public import UTMs.Binary14.Routes.Universal

/-!
# Comparing compiled inputs

The original twelve tables agree on every tape started in L. The
additional twelve agree on every nonempty program with a positive gap
and a valid queue, including words with extra right-hand blank cells.
-/

@[expose] public section

namespace UTMs.Binary14.Boundary

open List State StateTransition Watch Compact.Padding

def Input (w : Bits) : Prop :=
  ∃ (u xs : Bits) (g : ℕ), u ≠ [] ∧ Valid xs ∧
    More (Binary.input L (layout u g xs)) (Binary.input L w)

theorem Input.start {u xs : Bits} (hu : u ≠ []) (hv : Valid xs) (g : ℕ) :
    Input (layout u g xs) := by
  exact ⟨u,xs,g,hu,hv,Route.more_self _⟩

theorem Input.pad {w v : Bits} (h : Input w)
    (k : More (Binary.input L w) (Binary.input L v)) : Input v := by
  obtain ⟨u,xs,g,hu,hv,he⟩ := h
  exact ⟨u,xs,g,hu,hv,Route.more_trans he k⟩

theorem projection (f : Config → Option Config) (x : Config) :
    (eval (logged f) (x,0)).map Prod.fst = eval f x := by
  have h : Respects f (logged f) (fun u v => v.1 = u) := by
    rintro u ⟨v,i⟩ rfl
    cases hs : f v with
    | none => simp [logged,hs]
    | some a =>
      exact ⟨(a, if Event v then i+1 else i),rfl,
        .single (by simp only [logged,hs,Option.map_some]; rfl)⟩
  apply Part.ext
  intro y
  rw [Part.mem_map_iff]
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨w,he,hw⟩ := tr_eval_rev h (a₁ := x) rfl hv
    rwa [he]
  · intro hy
    obtain ⟨w,he,hw⟩ := tr_eval h (a₂ := (x,0)) rfl hy
    exact ⟨w,hw,he⟩

theorem read_none (t : Tape Bool) : read none t = Result.gap t := rfl

theorem observe_mode (p : Mode) {w : Bits} (h : Input w) :
    (eval (logStep p) (Binary.input L w,0)).map (observed p) =
      (eval (logStep none) (Binary.input L w,0)).map (observed none) := by
  obtain ⟨u,xs,g,hu,hv,hr⟩ := h
  have k (m : Mode) :
      (eval (logStep m) (Binary.input L w,0)).map (observed m) =
        (eval sweep (.live u g xs 0)).map measures := by
    refine Eq.trans ?_ (measurements m hu hv g)
    refine mapped (logged_respects (tm m)) (observed m) ?_ ⟨hr,rfl⟩
    rintro ⟨x,i⟩ ⟨y,j⟩ ⟨⟨n,he⟩,hi⟩
    change y = Compact.Padding.extra x n at he
    change i = j at hi
    subst y j
    rfl
  exact (k p).trans (k none).symm

theorem mode_result (p : Mode) {w : Bits} (h : Input w) (f : ℕ → ℕ) :
    (eval (tm p).step (Binary.input L w)).map (fun c => f (read p c.tape)) =
      (eval machine.step (Binary.input L w)).map (fun c => f (Result.gap c.tape)) := by
  have he := congrArg (Part.map (fun x : ℕ × ℕ => f x.1)) (observe_mode p h)
  rw [Part.map_map, Part.map_map, logStep, logStep, original] at he
  rw [← projection (tm p).step, ← projection machine.step, Part.map_map, Part.map_map]
  exact he

theorem mode_tally (p : Mode) {w : Bits} (h : Input w) :
    tally (tm p).step (Binary.input L w) = tally machine.step (Binary.input L w) := by
  have he := congrArg (Part.map Prod.snd) (observe_mode p h)
  rw [Part.map_map, Part.map_map, logStep, logStep, original] at he
  exact he

variable (p : Choice) {w : Bits} (h : Input w)

include h in
theorem same_result (f : ℕ → ℕ) :
    (eval (select p).step (Binary.input L w)).map (fun c => f (read (mode p) c.tape)) =
      (eval machine.step (Binary.input L w)).map (fun c => f (Result.gap c.tape)) := by
  cases p with
  | inl r => exact r.same_result _ f
  | inr e => exact mode_result (some e) h f

include h in
theorem same_tally :
    tally (select p).step (Binary.input L w) = tally machine.step (Binary.input L w) := by
  cases p with
  | inl r => exact r.same_tally _
  | inr e => exact mode_tally (some e) h

include h in
theorem equivalent :
    Halts (select p).step (Binary.input L w) ↔ Halts machine.step (Binary.input L w) :=
  Iff.of_eq (congrArg (fun x : Part ℕ => x.Dom) (same_result p h id))

end UTMs.Binary14.Boundary

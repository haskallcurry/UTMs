module

public import UTMs.Binary14.Readback.Cost
public import UTMs.Binary14.Readback.Effective
public import UTMs.Binary14.Routes.Prefix

/-!
# A uniform time bound for every source prefix

There is no stopping assumption. The timing argument charges for
the entire return at the end of the last packet, so the bound also
covers the earlier instant when the D0 observation becomes available.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q) (c : Binary.Config Q)

def Within (v : Cursor Q) := v.packets ≤ v.steps * budget (size c+v.steps)

theorem within_next {v : Cursor Q} {a : Binary.Action Q} (h : v.Valid M c)
    (hv : Within c v) (ha : M.fetch v.source = some a) : Within c (v.advance a) := by
  have he : M.step v.source = some (Binary.execute v.source.tape a) :=
    by rw [Binary.Machine.step,ha]; rfl
  obtain ⟨w,hw,hl,_⟩ := h.packet
  obtain ⟨_,_,_,n,_,hn,_,hc,_⟩ := one M hw he v.phase
  have hd : direction M v.source.state v.source.tape.read = a.move := by
    change M.table _ _ = _ at ha
    rw [direction,ha]; rfl
  rw [hl,increment,hd] at hc
  rw [hl,h.records] at hn
  have hp : (v.advance a).packets = v.packets + n := by
    simp only [Cursor.advance,h.sizes,widths_get]; omega
  rw [Within,hp,show (v.advance a).steps = v.steps+1 from rfl, Nat.succ_mul]
  have hb : budget (size c+v.steps) ≤ budget (size c+(v.steps+1)) := budget_mono (by omega)
  exact Nat.add_le_add (hv.trans (Nat.mul_le_mul_left _ hb)) (hn.trans hb)

theorem within (t : ℕ) : Within c (cursor M c t) := by
  suffices ∀ v, v.Valid M c → Within c v → Within c (follow M t v) from
    this _ (Cursor.load_valid M c) (Nat.zero_le _)
  induction t with
  | zero => intro v _ h; exact h
  | succ t ih =>
    intro v h hv
    rw [follow]
    cases ha : M.fetch v.source with
    | none => exact hv
    | some a => exact ih _ (h.next ha).1 (within_next M c h hv ha)

theorem cursor_at {t : ℕ} {d : Binary.Config Q} (hr : runFor M.step t c = some d) :
    (cursor M c t).steps = t ∧ (cursor M c t).source = d := by
  let v := cursor M c t
  obtain ⟨h,hl,hs⟩ := cursor_valid M c t
  change v.Valid M c at h
  change v.steps ≤ t at hl
  rcases hl.eq_or_lt with he|he
  · rw [← he,h.source] at hr
    exact ⟨he,Option.some.inj hr⟩
  · have hh : M.step v.source = none := by
      rw [Binary.Machine.step,hs.resolve_left he.ne]; rfl
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le he
    change t = v.steps+1+u at hu
    rw [hu,runFor_add,runFor_add,h.source,Option.bind_some,runFor,hh] at hr
    cases hr

/-- Each observation agrees with the actual step and happens within
the same polynomial bound as a complete run of that length. -/
theorem timed_trace (p : Route) {t : ℕ} {d : Binary.Config Q}
    (hr : runFor M.step t c = some d) :
    ∃ k s n z, observe M p (inputWord M c) t = Part.some (k,d,s) ∧
      n ≤ timeBound M (size c) t ∧ z ∈ Watch.monitor p.tm.step (k*period M) (start M c) ∧
      runFor p.tm.step n (start M c) = some z := by
  let v := cursor M c t
  have hv : Visible M p c v := visible M p c t
  obtain ⟨ht,hd⟩ : v.steps = t ∧ v.source = d := cursor_at M c hr
  rw [Visible,ht,hd] at hv
  obtain ⟨w,_,_,hp⟩ := (cursor_valid M c t).1.packet
  obtain ⟨n,z,hz,hn⟩ := Motion.prefix_steps_bound (show (initial M c).pos = 0 from rfl) hp
  obtain ⟨m,y,hm,hy,he⟩ := Route.monitor_time p (start M c).tape hz
  refine ⟨_,_,_,_,hv,?_,hy,he⟩
  have hk : v.packets ≤ bound (size c) t := by
    have hu : Within c v := within M c t
    rw [Within,ht] at hu
    rw [bound,Nat.succ_mul]
    omega
  have hs : (initial M c).data.length+v.packets+1 ≤ 336*work (size c) t := by
    rw [initial_size]
    have := capacity_le (size c)
    have := work_ge (size c) t
    have := hk.trans (bound_le _ _)
    omega
  have hh := Nat.pow_le_pow_left (Nat.mul_le_mul_right (period M) hs) 2
  rw [timeBound]
  change n ≤ 75*((_+v.packets+1)*period M)^2 at hn
  omega


theorem sample_of_observe {p : Route} {t k j : ℕ} {d : Binary.Config Q}
    (h : observe M p (inputWord M c) t = Part.some (k,d,j)) :
    sample M p (inputWord M c) k = Part.some (k,d,j) := by
  suffices ∃ i, sample M p (inputWord M c) i = Part.some (k,d,j) by
    obtain ⟨i,hi⟩ := this
    have hh := Part.eq_some_iff.mp hi
    rw [sample] at hh
    obtain ⟨u,_,hu⟩ := Part.mem_bind_iff.mp hh
    cases he : decode u.data with
    | none => rw [he] at hu; exact hu.choose.elim
    | some f =>
      rw [he] at hu
      have h' : (i,f) = (k,d,j) := Part.mem_unique (Part.mem_some _) hu
      rwa [show i = k from congrArg Prod.fst h'] at hi
  cases t with
  | zero => exact ⟨0,h⟩
  | succ t =>
    rw [observe] at h
    obtain ⟨u,_,hu⟩ := Part.mem_bind_iff.mp (Part.eq_some_iff.mp h)
    exact ⟨_,Part.eq_some_iff.mpr hu⟩

/-- An explicit finite observation. At the start read the input word.
At later checkpoints use only the cells strictly to the right of the head. -/
theorem timed_reader (p : Route) {t : ℕ} {d : Binary.Config Q}
    (hr : runFor M.step t c = some d) :
    ∃ k s n z, observe M p (inputWord M c) t = Part.some (k,d,s) ∧
      n ≤ timeBound M (size c) t ∧ z ∈ Watch.monitor p.tm.step (k*period M) (start M c) ∧
      runFor p.tm.step n (start M c) = some z ∧
      reader M (decide (k = 0)) (if k = 0 then inputWord M c else z.tape.right) =
        some (d,s) := by
  obtain ⟨k,s,n,z,h,hn,hz,he⟩ := timed_trace M c p hr
  refine ⟨k,s,n,z,h,hn,hz,he,?_⟩
  have hh := sample_of_observe M c h
  rw [sample_form] at hh
  by_cases hk : k = 0
  · rw [ite_eq_left hk] at hh
    rw [decide_eq_true hk,ite_eq_left hk]
    cases hf : reader M true (inputWord M c) with
    | none => rw [hf] at hh; exact (Part.eq_some_iff.mp hh).choose.elim
    | some f =>
      rw [hf] at hh
      exact congrArg (fun z : Point Q => some z.2)
        (show (k,f) = (k,d,s) from Part.some_injective hh)
  · rw [ite_eq_right hk,Part.eq_some_iff.mpr hz,Part.bind_some] at hh
    rw [decide_eq_false hk,ite_eq_right hk]
    cases hf : reader M false z.tape.right with
    | none => rw [hf] at hh; exact (Part.eq_some_iff.mp hh).choose.elim
    | some f =>
      rw [hf] at hh
      exact congrArg (fun z : Point Q => some z.2)
        (show (k,f) = (k,d,s) from Part.some_injective hh)

end UTMs.Binary14.Poly

module

public import UTMs.Binary.Stacks

/-!
# Broadcasting the new control and resetting the phase
-/

@[expose] public section

namespace UTMs.Binary

open List Genera Letter Kind

variable {Q : Type} (M : Machine Q)

/-- Copy all cells with a new tag. Only the trailer can change phase. -/
theorem copy_word {p p' : Bool} (t : Tape Bool) (a b : Kind → Letter Q)
    (hhead : Produces M p [a header] [b header] p)
    (hl : Produces M p [a L] [b L] p)
    (hr : Produces M p [a R] [b R] p)
    (htail : Produces M p [a trailer] [b trailer] p') :
    Produces M p (cells a t) (cells b t) p' :=
  ((hhead.append (hl.copy_cells (number t.left))).append
    (hr.copy_cells (number t.right))).append htail

/-- All broadcast symbols have width zero and so see the same scanned bit. -/
theorem second_generation (c : Config Q) (h : M.fetch c ≠ none) :
    Produces M c.tape.read (middle c) (finalWord c) c.tape.read := by
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h
  unfold Machine.fetch at ha
  have copy (k : Kind) : Produces M c.tape.read [broadcast c.state k]
      [reset c.state c.tape.read k] c.tape.read := by
    apply Produces.single
    · simp [output, ha]
    · exact Bool.xor_false _
  exact copy_word M c.tape (broadcast c.state) (reset c.state c.tape.read)
    (copy _) (copy _) (copy _) (copy _)

/-- If no instruction is defined, only the header emits a non-dummy child. -/
theorem second_stop (c : Config Q) (h : M.fetch c = none) :
    Produces M c.tape.read (middle c) [stop] c.tape.read := by
  unfold Machine.fetch at h
  have hh : Produces M c.tape.read [broadcast c.state header] [stop] c.tape.read :=
    .single (by simp [output, h]) (Bool.xor_false _)
  have he (k : Kind) (hk : k ≠ header) :
      Produces M c.tape.read [broadcast c.state k] [] c.tape.read :=
    .single (by simp [output, h, hk]) (Bool.xor_false _)
  exact ((hh.append ((he L (by decide)).erase_cells (number c.tape.left))).append
    ((he R (by decide)).erase_cells (number c.tape.right))).append (he trailer (by decide))

/-- The trailer XORs the broadcast bit with itself. -/
theorem third_generation (c : Config Q) :
    Produces M c.tape.read (finalWord c) (initial c) false := by
  apply copy_word M c.tape (reset c.state c.tape.read) (main c.state c.tape.read)
  · exact .single rfl (Bool.xor_false _)
  · exact .single rfl (Bool.xor_false _)
  · exact .single rfl (Bool.xor_false _)
  · exact .single rfl (Bool.xor_self _)

theorem initial_ne_nil (c : Config Q) : initial c ≠ [] := by simp [initial, cells]
theorem middle_ne_nil (c : Config Q) : middle c ≠ [] := by simp [middle, cells]
theorem finalWord_ne_nil (c : Config Q) : finalWord c ≠ [] := by simp [finalWord, cells]

theorem initial_no_stop (c : Config Q) : stop ∉ initial c := by simp [initial, cells]
theorem middle_no_stop (c : Config Q) : stop ∉ middle c := by simp [middle, cells]
theorem finalWord_no_stop (c : Config Q) : stop ∉ finalWord c := by simp [finalWord, cells]

theorem initial_clean (c : Config Q) : clean (initial c) = initial c := by
  apply filter_eq_self.mpr
  intro a ha
  simp [initial, cells] at ha
  rcases ha with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl <;> rfl

end UTMs.Binary

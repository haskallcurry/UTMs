module

public import UTMs.Binary14.Dense.Placement
public import UTMs.Binary14.Compact.Input

/-!
# A second physical layout for the four-position table

The displacement and printer size change with the contents of the
table. All packet and timing proofs apply through the same interface.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open Compact

variable {α : Type} (T : Rules α)

def frame : Frame T where
  scale := (book T).shape.scale
  h := (book T).shape.h
  h_pos := (book T).shape.h_pos
  scale_eq := (book T).shape.scale_eq
  before := (book T).shape.before
  before_gt := (book T).shape.before_gt
  Panel x := (book T).shape.Panel (mark T x)
  initialPanel x := (book T).shape.initial (mark T x)
  panelProg := (book T).panelProg
  raw x := (book T).raw (mark T x)
  panel_end := by
    intro x v hv
    rw [Shape.panel_length _ hv,Shape.before_ok,Shape.h]
    omega
  initial_ok x := (book T).shape.initial_ok (mark T x)
  panel_ok hv := (fits T).read_panel hv
  raw_length x := (fits T).raw_length (mark_lt T x)
  expose := expose T

theorem program : (frame T).program = (book T).program := rfl
theorem packet (x : α) : (frame T).packet x = (book T).packet (mark T x) := rfl
theorem scale : (frame T).scale = (book T).shape.scale := rfl
theorem depth : (frame T).depth = (book T).shape.depth := rfl

theorem cells : (frame T).cells = 156*2^(frame T).scale := by
  rw [← (frame T).scale_eq,Frame.cells]
  omega

end UTMs.Binary14.Dense

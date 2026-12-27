module

public import UTMs.Binary14.Compact.Build

/-!
# A lookup tile from a row of zeros

A tile starts with a list of bits, each followed by its complement.
Exactly one of each pair is a one. The one comes from two A commands
on a physical zero. The variable amount of intervening space comes
from the following physical one. This gives a constant command count.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List

def dual (b : Bool) : Bits := [b, !b]

def coded (w : Bits) : Bits := w.flatMap dual

@[simp] theorem coded_append (u v : Bits) : coded (u ++ v) = coded u ++ coded v :=
  flatMap_append

@[simp] theorem coded_length (w : Bits) : (coded w).length = 2*w.length :=
  Counter.uniform_length (f := dual) (fun _ => rfl) _

/-- Print each bit and its complement. Carry a pending zero to the next pair. -/
def paint (n : ℕ) : Bits → Bits
  | [] => cmds n
  | b :: w => cmds (n + (!b).toNat) ++ cmds 2 ++ paint b.toNat w

theorem paint_length (w : Bits) (n : ℕ) :
    (paint n w).length = 5*w.length + n + 1 := by
  induction w generalizing n with
  | nil => simp [paint, cmds]
  | cons b w ih =>
    rw [paint, length_append, length_append, ih, length_cons]
    cases b <;> simp [cmds] <;> omega

theorem paint_ok (w : Bits) (n : ℕ) :
    Chunk (paint n w) (true :: physical (replicate w.length false))
      (physical (replicate n false ++ coded w)) := by
  induction w generalizing n with
  | nil =>
    simp only [coded, flatMap_nil, append_nil, physical_zeros, paint]
    exact .single _ _
  | cons b w ih =>
    have h := ((Chunk.single (n + (!b).toNat) true).append (pulse_print 1 false)).append (ih b.toNat)
    rw [← physical_zeros, ← physical_append, ← physical_append, replicate_add] at h
    rw [paint, length_cons, replicate_succ, coded, flatMap_cons, ← coded]
    cases b <;> simp only [append_assoc] at h ⊢ <;> exact h

/-- One complete tile. The active prefix is followed by enough ones to
make the cost independent of the requested bits, then a long zero suffix. -/
def tile (s a : ℕ) (w : Bits) :=
  coded w ++ replicate a true ++ replicate (30*s-a) false

def tileProg (s a : ℕ) (w : Bits) :=
  cmds 0 ++ paint 0 w ++ (cmds (2*a) ++ cmds (30*s-a))

theorem tile_length {s a : ℕ} {w : Bits} (hw : w.length = s) (ha : a ≤ 6*s) :
    (tile s a w).length = 32*s := by
  simp only [tile, length_append, coded_length, hw, length_replicate]
  omega

theorem tile_prog {s a : ℕ} {w : Bits} (hw : w.length = s) (ha : a ≤ 6*s) :
    Build (tileProg s a w) (replicate (s+2) false) (tile s a w) (33*s+a) := by
  constructor
  · have h₀ := (Chunk.single 0 false).append (paint_ok w 0)
    rw [hw] at h₀
    have h := h₀.append (print_pair a (30*s-a) false).chunk
    rw [replicate_add (s+1) 1, physical_append, replicate_succ, tile]
    simpa only [singleton_append, cons_append, nil_append, copies_zero, replicate_zero,
      replicate_one, pulse, Bool.false_eq_true, ↓reduceIte, physical_append,
      append_assoc, tileProg] using! h
  · simp only [tileProg, length_append, paint_length, hw, length_replicate]
    simp only [cmds, length_append, length_replicate, length_singleton]
    omega

theorem tile_zeros {s a : ℕ} {w : Bits} (hw : w.length = s) (ha : a ≤ 6*s)
    (hs : 4 ≤ s) :
    At (tile s a w) (8*s) (replicate (16*(s+2)) false) := by
  have he : 30*s-a = (6*s-a) + 16*(s+2) + (8*s-32) := by omega
  rw [tile, he, replicate_add, replicate_add (6*s-a)]
  refine ⟨coded w ++ replicate a true ++ replicate (6*s-a) false, replicate (8*s-32) false, ?_, ?_⟩
  · simp only [append_assoc]
  · simp only [length_append, length_replicate, coded_length, hw]; omega

end UTMs.Binary14.Compact

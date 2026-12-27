module

public import UTMs.Binary14.Result.Terminal
public import UTMs.Binary.Broadcast

/-!
# Keeping the header first

We observe the source at the broadcast generation. It exposes the
scanned bit as the phase and the stack to the right as a count of
letters. Padding can occur between real letters and at the end.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open List Binary Binary.Letter Binary.Kind
open Expansion (phase)

variable {Q : Type}

abbrev Entries (Q : Type) := List (Entry (Letter Q))

def mark : Letter Q → Bool
  | broadcast _ R => true
  | _ => false

/-- The output is the binary number under and to the right of the final
head. The scanned bit is the least significant bit. -/
def answer (c : Binary.Config Q) := number (c.tape.read :: c.tape.right)

structure Shape (xs : List (Letter Q)) (a : Letter Q) (es : Entries Q) : Prop where
  clean_eq : clean (letters es) = xs
  first : ∃ u, letters es = a :: u

def Ready (c : Binary.Config Q) (es : Entries Q) :=
  Shape (middle c) (broadcast c.state header) es

def state (p : Bool) (es : Entries Q) : Counter.Cfg (Item (Letter Q)) :=
  ⟨phase p, row es⟩

theorem size_bound {c : Binary.Config Q} {es : Entries Q} (h : Ready c es) :
    number c.tape.left + number c.tape.right + 2 ≤ es.length := by
  have he := h.clean_eq
  have hh : (middle c).length ≤ (letters es).length := by
    rw [← he]; exact length_filter_le _ _
  simp only [length_letters, middle, Binary.cells, length_append, length_replicate,
    length_cons, length_nil] at hh
  omega

variable {xs zs : List (Letter Q)} {a b : Letter Q} {es : Entries Q} {p q : Bool}

theorem Shape.no_stop (h : Shape xs a es) (hn : stop ∉ xs) : stop ∉ letters es := by
  intro he
  exact hn (h.clean_eq ▸ mem_filter.mpr ⟨he, rfl⟩)

variable (M : Binary.Machine Q)

def next (p : Bool) (es : Entries Q) := spawn (grammar M) mark p (letters es)

theorem next_length (p : Bool) (es : Entries Q) : (next M p es).length = 2*es.length := by
  rw [next, spawn_length, length_letters]

theorem produce (hs : Shape xs a es) (hr : Produces M p xs zs q)
    (hf : ((grammar M).children p a).1 = b) : Shape zs b (next M p es) := by
  rw [next]
  constructor
  · rw [spawn_letters, next_clean, hs.clean_eq, hr.out]
  · obtain ⟨u, hu⟩ := hs.first
    rw [spawn_letters, hu, Genera.next_cons, hf]
    exact ⟨_, rfl⟩

theorem first_child {c c' : Binary.Config Q} (h : M.step c = some c') :
    ((grammar M).children false (main c.state c.tape.read header)).1 =
      broadcast c'.state header := by
  obtain ⟨⟨w, d, q⟩, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  unfold Binary.Machine.fetch at ht
  simp [grammar, children, output, ht, update, Binary.execute]

theorem second_child (c : Binary.Config Q) (h : M.fetch c ≠ none) :
    ((grammar M).children c.tape.read (broadcast c.state header)).1 =
      reset c.state c.tape.read header := by
  obtain ⟨_, ht⟩ := Option.ne_none_iff_exists'.mp h
  unfold Binary.Machine.fetch at ht
  simp [grammar, children, output, ht]

/-- A packet implementation is specified by one exact generation and its cost.
The four-position and eighteen-position constructions use the same source proof. -/
def Generates {β : Type} (tick : β → Option β) (load : Bool → Entries Q → β) (unit : ℕ) :=
  ∀ (es : Entries Q) (p : Bool), stop ∉ letters es →
    runFor tick (unit*es.length) (load p es) =
      some (load (Genera.advance (grammar M) p (letters es)) (next M p es))

namespace Generates

variable {M} {β : Type} {tick : β → Option β} {load : Bool → Entries Q → β} {unit : ℕ}
    (gen : Generates M tick load unit)
include gen

theorem advance (hs : Shape xs a es) (hr : Produces M p xs zs q) (hn : stop ∉ xs) :
    runFor tick (unit*es.length) (load p es) = some (load q (next M p es)) := by
  have h := gen es p (hs.no_stop hn)
  rwa [advance_clean, hs.clean_eq, hr.phase] at h

theorem step {c c' : Binary.Config Q} (hs : Ready c es) (h : M.step c = some c') :
    ∃ ys, Ready c' ys ∧ ys.length = 8*es.length ∧
      runFor tick (7*unit*es.length) (load c.tape.read es) =
        some (load c'.tape.read ys) := by
  have hf : M.fetch c ≠ none := Option.ne_none_iff_exists'.mpr
    (by obtain ⟨_, hx, _⟩ := Option.map_eq_some_iff.mp h; exact ⟨_, hx⟩)
  have h₁ := second_generation M c hf
  have h₂ := third_generation M c
  have h₃ := first_generation M h
  have s₁ := produce M hs h₁ (second_child M c hf)
  have s₂ := produce M s₁ h₂ (b := main c.state c.tape.read header) rfl
  have s₃ := produce M s₂ h₃ (first_child M h)
  have r₁ := gen.advance hs h₁ (middle_no_stop c)
  have r₂ := gen.advance s₁ h₂ (finalWord_no_stop c)
  have r₃ := gen.advance s₂ h₃ (initial_no_stop c)
  let u := next M c.tape.read es
  let v := next M c.tape.read u
  refine ⟨_, s₃, ?_, ?_⟩
  · simp only [next_length]; omega
  · have he : 7*unit*es.length = unit*es.length + (unit*u.length + unit*v.length) := by
      simp only [u, v, next_length, Nat.mul_assoc]
      rw [Nat.mul_left_comm unit 2, Nat.mul_left_comm unit 2, Nat.mul_left_comm unit 2]
      omega
    rw [he, runFor_add, r₁, Option.bind_some, runFor_add, r₂, Option.bind_some, r₃]

end Generates

variable [DecidableEq Q]

def target := table (grammar M) mark

theorem generates : Generates M (target M).tick state 496 :=
  generation (grammar M) mark

theorem advance (hs : Shape xs a es) (hr : Produces M p xs zs q) (hn : stop ∉ xs) :
    runFor (target M).tick (496*es.length) (state p es) = some (state q (next M p es)) :=
  (generates M).advance hs hr hn

theorem simulate_one {c c' : Binary.Config Q} (hs : Ready c es) (h : M.step c = some c') :
    ∃ ys, Ready c' ys ∧ ys.length = 8*es.length ∧
      runFor (target M).tick (3472*es.length) (state c.tape.read es) =
        some (state c'.tape.read ys) :=
  (generates M).step hs h

end UTMs.Binary14.Result

module

public import UTMs.Binary14.Reduce.Program
public import UTMs.Binary14.Reduce.Index

/-!
# Reachability roots of the reduced decision program

The initial scan can only start with a fresh header, fresh tape
records and a marked timer. Every possible source tape is allowed,
including an arbitrary split into left and right stacks.
-/

@[expose] public section

namespace UTMs.Binary14.Reduce.Decision

open List Parity
open Poly (Token Value Cell target initial control)

variable {Q : Type} (M : Binary.Machine Q) (c : Binary.Config Q)

local instance : Inhabited (Token Q) := ⟨.drain false⟩

def fresh (q : Q) (b : Bool) : List (Letter (Poly.Control Q) Cell) :=
  let s : Poly.Control Q := ⟨q,b,.check⟩
  let d := Poly.direction M q b
  .head s false :: .body s (.timer true) ::
    [Dir.left,Dir.right].flatMap fun e => [false,true].map fun x =>
      .body s (.record (Poly.init d (.bit e x)))

def roots : List (Token Q) :=
  (M.states.flatMap fun q => [false,true].flatMap (fresh M q)).flatMap Gate.start

theorem fresh_mem (x : Letter (Poly.Control Q) Cell)
    (hx : x ∈ Controller.row false (control c) (Poly.memory M c (Poly.load c))) :
    x ∈ fresh M c.state c.tape.read := by
  rw [Controller.row,mem_cons] at hx
  rcases hx with rfl | hx
  · exact mem_cons_self
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
  rw [Poly.memory,Poly.beginRow,Poly.row,mem_append] at hu
  rcases hu with hu|hu
  · obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hv
    have hh : ∃ e b, z = Value.bit e b := by
      rw [Poly.load,mem_append] at hz
      rcases hz with h|h <;> obtain ⟨b,_,rfl⟩ := mem_map.mp h <;> exact ⟨_,_,rfl⟩
    obtain ⟨e,b,rfl⟩ := hh
    exact mem_cons_of_mem _ (mem_cons_of_mem _ (mem_flatMap.mpr
      ⟨e,by cases e <;> simp,mem_map.mpr ⟨b,by cases b <;> simp,rfl⟩⟩))
  · obtain ⟨b,hb,rfl⟩ := mem_map.mp hu
    obtain ⟨_,rfl⟩ := mem_replicate.mp hb
    exact mem_cons_of_mem _ mem_cons_self

theorem cover : ∀ x ∈ (initial M c).data, x ∈ roots M := by
  intro x hx
  change x ∈ (Controller.row false (control c) (Poly.memory M c (Poly.load c))).flatMap
    Gate.start at hx
  obtain ⟨a,ha,hh⟩ := mem_flatMap.mp hx
  exact mem_flatMap.mpr ⟨a,mem_flatMap.mpr ⟨c.state,M.covers _,mem_flatMap.mpr
    ⟨c.tape.read,by cases c.tape.read <;> simp,fresh_mem _ _ a ha⟩⟩,hh⟩

variable [DecidableEq Q]

def plan := reduce (table M) (roots M)

theorem certified : (plan M).Valid (table M) (roots M) := valid _ _

theorem active : (plan M).Active (table M) (initial M c) :=
  (certified M).active (Nat.zero_lt_succ _) (cover M c)

def rules := (plan M).rules (table M)

theorem smaller : (rules M).depth ≤ (target M).rules.depth :=
  depth_le (table M) (roots M)

def word := (plan M).word (table M) (initial M c) 0

def cells := (plan M).cells (table M) 0 (4*(Poly.size c+Poly.capacity (Poly.size c)+1)) 0

theorem word_length : (word M c).length = cells M c := by
  rw [word,Plan.word_length,Poly.initial_size]; rfl

theorem first_bit : (word M c).head? = some true := Plan.first_bit _ _ _ _

def image := (plan M).image (table M) (initial M c) 0

def fileWord := Compact.Buffer.unpack (image M c).output

theorem exported : fileWord M c = word M c ++ replicate (Compact.Buffer.padding (cells M c)) false :=
  by rw [fileWord,image,(Plan.image_ok _ _ _ _).output,← word,word_length]

theorem exported_size : (image M c).output.size = (cells M c+7)/8 := by
  have hh := congrArg List.length (exported M c)
  rw [fileWord,Compact.Buffer.unpack_length,length_append,length_replicate,word_length,
    Compact.Buffer.padding] at hh
  omega

theorem padding : Compact.Padding.More (Binary.input .L (word M c))
    (Binary.input .L (fileWord M c)) := by
  rw [exported]; exact Compact.Padding.start _ _ _

end UTMs.Binary14.Reduce.Decision

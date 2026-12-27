module

public import UTMs.Binary14.Solo.Run
public import UTMs.Binary14.Reduce.Program

/-!
# A single reduced table for every starting tape

Enumerate the initial header and all possible initialized records for
each source state and bit. Both clock memberships are allowed. The
reachability search and class checker only depend on this finite list.
-/

@[expose] public section

namespace UTMs.Binary14.Solo

open List Reduce

variable {Q : Type} (M : Binary.Machine Q) (c : Binary.Config Q)

def choices : Memory :=
  Poly.values.flatMap fun x => [false,true].map fun b => (x,b)

theorem choices_all (z : Poly.Value × Bool) : z ∈ choices := by
  rcases z with ⟨x,b⟩
  have hx : x ∈ Poly.values := by
    cases x with
    | spent => decide
    | bit d y => cases d <;> cases y <;> decide
  exact mem_flatMap.mpr ⟨x,hx,mem_map.mpr ⟨b,by cases b <;> decide,rfl⟩⟩

def roots : List (Token Q) :=
  M.states.flatMap fun q => [false,true].flatMap fun b =>
    (Controller.start (Control.mk q b .pick) (choices.map (init (Poly.direction M q b)))).data

theorem cover : ∀ x ∈ (initial M c).data, x ∈ roots M := by
  intro x hx
  refine mem_flatMap.mpr ⟨c.state,M.covers _,mem_flatMap.mpr
    ⟨c.tape.read,by cases c.tape.read <;> decide,?_⟩⟩
  simp only [initial,config,control,Controller.start,Controller.records,mem_append,mem_map] at hx ⊢
  rcases hx with h|⟨y,⟨z,_,he⟩,hh⟩
  · exact .inl h
  · exact .inr ⟨y,⟨z,choices_all _,he⟩,hh⟩

variable [DecidableEq Q]

def plan := reduce (table M) (roots M)

theorem certified : (plan M).Valid (table M) (roots M) := valid _ _

theorem active : (plan M).Active (table M) (initial M c) :=
  (certified M).active (Nat.zero_lt_succ _) (cover M c)

def rules := (plan M).rules (table M)

def word := (plan M).word (table M) (initial M c) 0

def cells := (plan M).cells (table M) 0 (4+records (Poly.size c)) 0

theorem word_length : (word M c).length = cells M c := by
  rw [word,Plan.word_length,initial_size]; rfl

theorem first_bit : (word M c).head? = some true := Plan.first_bit _ _ _ _

def image := (plan M).image (table M) (initial M c) 0

def fileWord := Compact.Buffer.unpack (image M c).output

theorem exported : fileWord M c = word M c ++ replicate (Compact.Buffer.padding (cells M c)) false :=
  by rw [fileWord,image,(Plan.image_ok _ _ _ _).output,← word,word_length]

theorem exported_size : (image M c).output.size = (cells M c+7)/8 := by
  rw [image,Plan.image_size _ _ _ _ (Plan.image_ok _ _ _ _),initial_size]
  rfl

theorem padding : Compact.Padding.More (Binary.input .L (word M c))
    (Binary.input .L (fileWord M c)) := by
  rw [exported]; exact Compact.Padding.start _ _ _

end UTMs.Binary14.Solo

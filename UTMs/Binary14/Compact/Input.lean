module

public import UTMs.Binary14.Compact.Timed

/-!
# A finite binary input for the four-position table

The prefix-XOR memory depends on the rules alone. The remainder is a
gap, the initial packet queue and an incomplete packet for the counter.
-/

@[expose] public section

namespace UTMs.Binary14.Compact.Frame

open List StateTransition

variable {α : Type} {T : Rules α} (P : Frame T)

def storeWord := Grill13.encode P.depth P.program

def payload (c : Counter.Cfg α) :=
  physical (c.data.flatMap P.packet ++ replicate (c.pos*P.unitSize) false)

def input (g : ℕ) (c : Counter.Cfg α) :=
  pairs P.storeWord ++ false :: queue (g+2) (P.payload c)

def start (g : ℕ) (c : Counter.Cfg α) :=
  back .L (memory P.storeWord) (queue (g+2) (P.payload c))

theorem timed (g : ℕ) (c : Counter.Cfg α) (hq : c.pos < 4) :
    P.Timed g c (P.start g c) := by
  refine ⟨hq, _, replicate (c.pos*P.unitSize) false, 0, P.packed_input _, length_replicate, ?_⟩
  simp only [start, storeWord, layout, running, store, replicate_zero, nil_append, payload]

theorem payload_length (c : Counter.Cfg α) :
    (P.payload c).length = P.cells*c.data.length + c.pos*(2*P.unitSize) := by
  rw [payload, physical_length, length_append, length_replicate,
    Counter.uniform_length (fun x => (P.packet_ok x).1), Nat.mul_add,
    Nat.mul_left_comm 2 c.pos, ← Nat.mul_assoc 2 P.period,
    show 2*P.period = P.cells by rw [period, cells]; omega]

variable [Nonempty α]

theorem program_cells : (pairs P.storeWord).length = 2^(P.depth+1) := by
  obtain ⟨x⟩ := ‹Nonempty α›
  rw [pairs, Counter.uniform_length (m := 2) (fun _ => rfl), storeWord,
    packed_length (P.program_length x), Nat.pow_succ, Nat.mul_comm]

theorem input_length (g : ℕ) (c : Counter.Cfg α) :
    (P.input g c).length = 2^(P.depth+1) + g + 5 +
      P.cells*c.data.length + c.pos*(2*P.unitSize) := by
  simp only [input, queue, length_append, length_cons, length_nil, length_replicate,
    program_cells, payload_length]
  omega

theorem store_ne_nil : P.storeWord ≠ [] := by
  obtain ⟨x⟩ := ‹Nonempty α›
  exact packed_ne_nil (P.program_length x)

theorem first_bit (g : ℕ) (c : Counter.Cfg α) : (P.input g c).head? = some true := by
  obtain ⟨b, u, he⟩ := exists_cons_of_ne_nil P.store_ne_nil
  rw [input, he]; rfl

theorem join_starts (g : ℕ) (c : Counter.Cfg α) :
    ∃ z, Reaches Watch.quiet (Binary.input .L (P.input g c)) z ∧
      Reaches Watch.quiet (P.start g c) z := by
  let r := queue (g+2) (P.payload c)
  have h₁ : Reaches Watch.quiet (Binary.input .L (P.input g c))
      (back .L [false] (pairs P.storeWord ++ false :: r)) := by
    obtain ⟨b, u, he⟩ := exists_cons_of_ne_nil P.store_ne_nil
    rw [input, he]; exact .single rfl
  have h₂ : Reaches Watch.quiet (P.start g c) (back .L [false] (pairs P.storeWord ++ false :: r)) :=
    (enter_program_quiet P.storeWord [false] r P.store_ne_nil).to_reflTransGen
  exact ⟨_,h₁,h₂⟩

theorem left_start (g : ℕ) (c : Counter.Cfg α) :
    eval machine.step (Binary.input .L (P.input g c)) = eval machine.step (P.start g c) := by
  obtain ⟨_,h₁,h₂⟩ := P.join_starts g c
  exact (reaches_eval (Watch.plain h₁)).trans (reaches_eval (Watch.plain h₂)).symm

theorem first_event (g : ℕ) (c : Counter.Cfg α) {k : ℕ} (hk : 0 < k) :
    Watch.watch k (Binary.input .L (P.input g c)) = Watch.watch k (P.start g c) := by
  obtain ⟨_,h₁,h₂⟩ := P.join_starts g c
  exact (Watch.advance h₁ hk).trans (Watch.advance h₂ hk).symm

theorem input_correct (g : ℕ) (c : Counter.Cfg α) (hq : c.pos < 4) :
    Halts machine.step (Binary.input .L (P.input g c)) ↔ Halts T.tick c := by
  unfold Halts
  rw [left_start]
  exact (P.timed g c hq).halts_iff

end UTMs.Binary14.Compact.Frame

namespace UTMs.Binary14.Compact.Rules

open List StateTransition

variable {α : Type} (T : Rules α)

def storeWord := Grill13.encode T.depth T.program

def payload (c : Counter.Cfg α) :=
  physical (c.data.flatMap T.packet ++ replicate (c.pos*T.unitSize) false)

def input (g : ℕ) (c : Counter.Cfg α) :=
  pairs T.storeWord ++ false :: queue (g+2) (T.payload c)

def start (g : ℕ) (c : Counter.Cfg α) :=
  back .L (memory T.storeWord) (queue (g+2) (T.payload c))

theorem timed (g : ℕ) (c : Counter.Cfg α) (hq : c.pos < 4) :
    T.Timed g c (T.start g c) :=
  T.frame.timed g c hq

theorem payload_length (c : Counter.Cfg α) :
    (T.payload c).length = T.cells*c.data.length + c.pos*(2*T.unitSize) :=
  T.frame.payload_length c

variable [Nonempty α]

theorem program_cells : (pairs T.storeWord).length = 2^(T.depth+1) :=
  T.frame.program_cells

theorem input_length (g : ℕ) (c : Counter.Cfg α) :
    (T.input g c).length = 2^(T.depth+1) + g + 5 +
      T.cells*c.data.length + c.pos*(2*T.unitSize) :=
  T.frame.input_length g c

theorem store_ne_nil : T.storeWord ≠ [] :=
  T.frame.store_ne_nil

theorem first_bit (g : ℕ) (c : Counter.Cfg α) : (T.input g c).head? = some true :=
  T.frame.first_bit g c

theorem join_starts (g : ℕ) (c : Counter.Cfg α) :
    ∃ z, Reaches Watch.quiet (Binary.input .L (T.input g c)) z ∧
      Reaches Watch.quiet (T.start g c) z :=
  T.frame.join_starts g c

theorem left_start (g : ℕ) (c : Counter.Cfg α) :
    eval machine.step (Binary.input .L (T.input g c)) = eval machine.step (T.start g c) :=
  T.frame.left_start g c

theorem first_event (g : ℕ) (c : Counter.Cfg α) {k : ℕ} (hk : 0 < k) :
    Watch.watch k (Binary.input .L (T.input g c)) = Watch.watch k (T.start g c) :=
  T.frame.first_event g c hk

theorem input_correct (g : ℕ) (c : Counter.Cfg α) (hq : c.pos < 4) :
    Halts machine.step (Binary.input .L (T.input g c)) ↔ Halts T.tick c :=
  T.frame.input_correct g c hq

end UTMs.Binary14.Compact.Rules

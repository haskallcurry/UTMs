module

public import UTMs.Binary14.Output

/-!
# One packet, one pass over the word program

A packet consists of a full period of bits. Only the sample sites carry
information. The prefix and suffix are ignored.
-/

@[expose] public section

namespace UTMs.Binary14.Counter.Table

open List Words StateTransition

variable {α : Type} (T : Table α)

def before := 140*T.h
def afterSize := T.period - T.before - 16*T.samples

theorem sizes : T.before + 16*T.samples + T.afterSize = T.period := by
  have := T.samples_fit
  rw [afterSize, before, period]; omega

variable [DecidableEq α]

def program := pad T.before ++ sparse T.sites ++ pad T.afterSize

theorem program_length : T.program.length = T.period := by
  rw [program, length_append, length_append, length_pad, length_pad,
    length_sparse, sites_length, sizes]

theorem program_cost : price T.program = 2^T.costExp := by
  rw [price, program_length, program, flatten_append, flatten_append, flatten_pad,
    flatten_pad, flatten_sparse, nil_append, append_nil, sites_cost, period, ← cost_power]
  omega

def Packet (x : α) (w : Word) : Prop :=
  w.length = T.period ∧ ∀ i < T.samples, w[T.before + 16*i]? = (T.code x)[i]?

theorem read_packet {x : α} {w : Word} (hv : T.Packet x w) :
    Reads T.program w (T.raw x) := by
  obtain ⟨hl, he⟩ := hv
  have hs := T.sizes
  let left := w.take T.before
  let mid := (w.drop T.before).take (16*T.samples)
  let right := (w.drop T.before).drop (16*T.samples)
  have hl' : left.length = T.before := by
    unfold left
    rw [length_take, Nat.min_eq_left (by omega)]
  have hm : mid.length = 16*T.samples := by
    simp only [mid, length_take, length_drop]
    omega
  have hr : right.length = T.afterSize := by
    simp only [right, length_drop]
    omega
  have hmid := (T.read_sites x).sparse_run mid (by rw [code_length, hm]) (by
    intro i hi
    rw [code_length] at hi
    simp only [mid, getElem?_take, show 16*i < 16*T.samples by omega, ↓reduceIte,
      getElem?_drop]
    exact he i hi)
  have h := ((read_pad left).append hmid).append (read_pad right)
  rw [hl', hr, nil_append, append_nil, append_assoc (as := left)] at h
  simp only [left, mid, right, take_append_drop] at h
  exact h

def packet (x : α) : Word :=
  replicate T.before false ++ (T.code x).flatMap (fun b => b :: replicate 15 false) ++
    replicate T.afterSize false

theorem packet_ok (x : α) : T.Packet x (T.packet x) := by
  let f := fun b : Bool => b :: replicate 15 false
  have hl (b) : (f b).length = 16 := rfl
  constructor
  · rw [packet, length_append, length_append, length_replicate, length_replicate,
      uniform_length hl, code_length, sizes]
  · intro i hi
    have hu : i < (T.code x).length := by rw [code_length]; exact hi
    have hsplit : T.code x = (T.code x).take i ++ (T.code x)[i] :: (T.code x).drop (i+1) :=
      by rw [← drop_eq_getElem_cons hu, take_append_drop]
    rw [packet, getElem?_eq_getElem hu]
    conv_lhs => pattern T.code x; rw [hsplit]
    rw [flatMap_append, flatMap_cons, append_assoc, append_assoc,
      getElem?_append_right (by rw [length_replicate]; omega), length_replicate,
      Nat.add_sub_cancel_left, append_assoc,
      getElem?_append_right (by rw [uniform_length hl, length_take, Nat.min_eq_left hu.le]),
      uniform_length hl, length_take, Nat.min_eq_left hu.le, Nat.sub_self]
    rfl

theorem drain_pad {q : ℕ} (hq : q < 18) {xs : Word} (h : xs.length = q*T.unitSize) :
    Halts Words.tick ⟨T.program, xs⟩ := by
  have he : xs.length ≤ T.before := by
    rw [h, unitSize, before, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have hp : pad T.before = pad xs.length ++ pad (T.before-xs.length) := by
    rw [pad, pad, pad, replicate_append_replicate, Nat.add_sub_of_le he]
  rw [program, hp, append_assoc, append_assoc]
  exact skip_pad _ _

end UTMs.Binary14.Counter.Table

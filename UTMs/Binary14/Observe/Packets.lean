module

public import UTMs.Binary14.Observe.Words

/-!
# Reading packets from their sample sites

Count the zeros in the first address. The result indexes the original
packet label. Only the length of the partial packet at the end matters.
-/

@[expose] public section

namespace UTMs.Binary14.Observe

open List Words Counter

variable {α : Type} (T : Table α)

def samples (u : Word) :=
  (range T.r).map (fun i => u[T.before + 16*i]?.getD false)

def readLabel (u : Word) := T.letters[((samples T u).filter (!·)).length]?

def packets (xs : Word) : Counter.Cfg α :=
  ⟨xs.length % T.period / T.unitSize, (chunks T.period xs).filterMap (readLabel T)⟩

def parse (r : Word) := packets T (unpack (half T.costExp) (bits r))

variable {T} [DecidableEq α]

theorem samples_eq {x : α} {u : Word} (h : T.Packet x u) :
    samples T u = T.address x false := by
  apply ext_getElem (by rw [samples, length_map, length_range, T.address_length])
  intro i _ hi
  have hr := hi
  rw [T.address_length] at hr
  have he := h.2 i (by rw [Table.samples]; omega)
  rw [Table.code, append_assoc, getElem?_append_left hi, getElem?_eq_getElem hi] at he
  simp only [samples, getElem_map, getElem_range, he, Option.getD_some]

theorem readLabel_eq {x : α} {u : Word} (h : T.Packet x u) : readLabel T u = some x := by
  rw [readLabel, samples_eq h, Table.address, filter_append]
  simp only [filter_replicate, Bool.not_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
    append_nil, length_replicate, T.get_number]

theorem packets_eq {xs : List α} {u v : Word} {q : ℕ} (h : T.Packed xs u)
    (hv : v.length = q*T.unitSize) (hq : q < 18) : packets T (u ++ v) = ⟨q, xs⟩ := by
  induction h with
  | nil =>
    have hu : 0 < T.unitSize := Nat.mul_pos (by decide) T.h_pos
    have hl : v.length < T.period := by
      rw [hv, show T.period = 18*T.unitSize from by rw [Table.period, Table.unitSize]; omega]
      exact Nat.mul_lt_mul_of_pos_right hq hu
    rw [nil_append, packets, chunks_short hl, Nat.mod_eq_of_lt hl, hv, Nat.mul_div_cancel _ hu]
    rfl
  | @cons x xs p rest hp _ ih =>
    rw [append_assoc, packets, length_append, hp.1, Nat.add_mod_left,
      chunks_cons hp.1 T.period_pos, filterMap_cons, readLabel_eq hp]
    exact congrArg (fun c : Counter.Cfg α => (⟨c.pos, x :: c.data⟩ : Counter.Cfg α)) ih

theorem parse_queue (g k : ℕ) {c : Counter.Cfg α} {u v : Word}
    (hu : T.Packed c.data u) (hv : v.length = c.pos*T.unitSize) (hq : c.pos < 18) :
    parse T (queue g (data (half T.costExp) (u ++ v)) ++ replicate k false) = c := by
  rw [parse, bits_queue (valid_data _ _), unpack_data (show 0 < half T.costExp from Nat.two_pow_pos _)]
  exact packets_eq hu hv hq

theorem parse_timed {c : Counter.Cfg α} {n : ℕ} {s : Config} (h : T.Timed n c s) (k : ℕ) :
    parse T (s.tape.right ++ replicate k false) = c := by
  obtain ⟨hq, _, _, _, hu, hv, rfl⟩ := h
  exact parse_queue _ k hu hv hq

end UTMs.Binary14.Observe

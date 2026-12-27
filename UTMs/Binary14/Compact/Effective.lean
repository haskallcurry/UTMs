module

public import UTMs.Binary14.Compact.Size

/-!
# Effective input and output for the compact compiler

For each source table and start state the translation is primitive
recursive. The gap reader is independent of both choices.
-/

@[expose] public section

namespace UTMs.Binary14.Compact

open List Primrec
open Result (entry initial initial_length compute answer)

theorem bias_primrec (H : ℕ) : Primrec (bias H) :=
  Primrec.ite (nat_lt.comp .id (const H)) .id
    (nat_mul.comp (nat_mul.comp (nat_mul.comp (const 27) .id) (const 156)) (const H))

variable {Q : Type} [DecidableEq Q] (M : Binary.Machine Q)

def encodeLetter (x : Binary.Letter Q) := physical ((first (entry x)).flatMap (target M).packet)

def padBits (b : Bool) := physical (replicate (phase b * (target M).unitSize) false)

theorem payload_layout (c : Binary.Config Q) :
    (target M).payload (state c.tape.read (initial c)) =
      (Binary.middle c).flatMap (encodeLetter M) ++
      (replicate ((initial c).length - (Binary.middle c).length) .dummy).flatMap (encodeLetter M) ++
      padBits M c.tape.read := by
  rw [initial_length]
  unfold Rules.payload state row initial encodeLetter padBits
  simp only [physical, map_append, flatMap_append, flatMap_map, flatMap_assoc]

theorem inputWord_primrec (q : Q) :
    Primrec fun w => inputWord M (Binary.input q w) := by
  have hg := nat_add.comp ((bias_primrec (2^(target M).scale)).comp
      (Result.initial_size_primrec q)) (const 2)
  have hp : Primrec fun w => (target M).payload
      (state (Binary.input q w).tape.read (initial (Binary.input q w))) :=
    (Result.padded_primrec q (encodeLetter M) (padBits M)).of_eq fun _ =>
      (payload_layout M _).symm
  exact list_append.comp (const (pairs (target M).storeWord))
    (list_cons.comp (const false) (Result.queue_primrec.comp hg hp))

/-- A fixed compact program, one primitive recursive input map and one
run-length decoder suffice to interpret all partial recursive programs. -/
theorem interpreter :
    ∃ (Q : Type) (M : Binary.Machine Q) (_ : DecidableEq Q) (q : Q)
      (w : ℕ → ℕ → Bits) (read : ℕ → ℕ),
      Primrec₂ w ∧ Primrec read ∧ ∀ i n,
        compute read (inputWord M (Binary.input q (w i n))) =
          (Denumerable.ofNat Nat.Partrec.Code i).eval n := by
  classical
  obtain ⟨Q, N, q, w, d, hw, hd, he⟩ := Result.Stack.of_partrec universalEval_partrec
  refine ⟨Q, N, inferInstance, q, fun i n => w (Nat.pair i n),
    d ∘ readGap, hw.comp₂ Primrec₂.natPair, hd.comp read_primrec, ?_⟩
  intro i n
  have ht := he (Nat.pair i n)
  rw [universalEval, Nat.unpair_pair] at ht
  change Part.map (d ∘ fun t : Config => readGap (Result.gap t.tape)) _ = _
  rw [← Part.map_map, ← compute, universal, Part.map_map, ht]

end UTMs.Binary14.Compact

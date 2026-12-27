module

public import UTMs.Binary14.Poly.Cost

/-!
# Physical time up to any completed packet

Each successful deletion and each append costs one D0 event.
A prefix ends at a return to the left edge. Charging for the
remaining deletions and a failed deletion can only increase the cost.
-/

@[expose] public section

namespace UTMs.Binary14.Motion

open State List
open Compact (Rules physical physical_length)

variable {α : Type} {T : Rules α} {c d : Counter.Cfg α} {k : ℕ}

theorem printed_count (h : runFor T.tick k c = some d) :
    k*T.cells+(printed T k c).ones = k*2^T.depth := by
  induction k generalizing c with
  | zero => simp [printed,Timing.printed,Stats.nil]
  | succ k ih =>
    rw [runFor] at h
    obtain ⟨e,he,hk⟩ := Option.bind_eq_some_iff.mp h
    rcases c with ⟨q,_|⟨x,xs⟩⟩
    · cases he
    · have hp := chunk_length (T.read (T.packet_ok x)).chunk
      rw [physical_length,(T.packet_ok x).1,T.program_length x] at hp
      have hh : 2*T.period = T.cells := by rw [Rules.period,Rules.cells]; omega
      rw [hh] at hp
      have := ih hk
      rw [printed,Timing.printed]
      simp only [he,Option.getD,Stats.app_ones,Nat.succ_mul]
      change (k*T.cells+T.cells) + ((Stats.ofBits (physical (T.raw x))).ones +
        (printed T k e).ones) = _
      omega

theorem cost_mono {P n m l : ℕ} {a : Stats} (h : m ≤ l) : cost P 0 0 n m a ≤ cost P 0 0 n l a := by
  have he := Nat.add_le_add_right h a.ones
  have h₁ := Nat.mul_le_mul he
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 he) (4*(P+0)+7))
  have h₂ := Nat.mul_le_mul h (Nat.add_le_add_left h (2*(0+2)+2))
  unfold cost
  dsimp only
  omega

theorem prefix_steps_bound [Nonempty α] (hq : c.pos = 0) (h : runFor T.tick k c = some d) :
    ∃ n z, runFor (Watch.logged step) n (Binary.input L (T.input 0 c),0) =
      some (z,k*2^T.depth) ∧ n ≤ 75*((c.data.length+k+1)*2^T.depth)^2 := by
  let w := c.data.flatMap T.packet ++ replicate (c.pos*T.unitSize) false
  have hw : Layout T c w := ⟨by omega, _, _, T.packed_input _, length_replicate, rfl⟩
  obtain ⟨v,_,ht⟩ := follow hw h 0 0
  have hs : Counted 1 0 (Binary.input L (T.input 0 c))
      (ready T.depth 0 0 T.program (physical w)) := by
    change Counted 1 0 _ (beginAt T.storeWord (queue (0+2) (T.payload c)))
    obtain ⟨b,bs,he⟩ := exists_cons_of_ne_nil T.store_ne_nil
    rw [Rules.input, he]; intro i; rfl
  obtain ⟨hb,n,hn,he⟩ := ht
  have hi := hs.trans hn 0
  simp only [printed_count h,Nat.zero_add] at hi
  refine ⟨_,_,hi,?_⟩
  have hd : k*T.cells ≤ (T.payload c).length + (printed T k c).size :=
    (Nat.le_add_left _ _).trans (le_of_eq hb)
  have hx := cost_mono (P := 2^T.depth) (n := (T.payload c).length) (a := printed T k c) hd
  change n+2*(physical v).count false = cost (2^T.depth) 0 0 (T.payload c).length
    (k*T.cells) (printed T k c) + 2*(T.payload c).count false at he
  refine le_trans (b := duration (2^T.depth) 0 (T.payload c).length
    ((T.payload c).count false) (printed T k c)) ?_ ?_
  · unfold duration
    dsimp only
    omega
  · exact input_bound T c hq k

end UTMs.Binary14.Motion

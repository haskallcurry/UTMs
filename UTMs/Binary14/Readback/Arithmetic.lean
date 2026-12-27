module

public import UTMs.Binary14.Readback.Reader

/-!
# Effective arithmetic for observation

The binary address reader has a fixed number of input positions.
The variable-length sum for the next checkpoint uses a pair of
accumulators, updated by ordinary primitive recursion.
-/

@[expose] public section

namespace UTMs.Binary14

open Primrec List

namespace Compact

theorem read_address_primrec (k : ℕ) : Primrec (readAddress k) := by
  induction k with
  | zero => exact const 0
  | succ k ih =>
    have hh : Primrec fun w : Bits => w.headD false :=
      (option_getD.comp list_head? (const false)).of_eq fun _ => headD_eq_head?_getD.symm
    exact nat_add.comp (nat_mul.comp (const _) ((dom_bool Bool.toNat).comp hh))
      (ih.comp (list_drop.comp (const 4) .id))

theorem Rules.label_primrec {α : Type} [Primcodable α] (T : Rules α)
    (h : ∀ i ≥ T.size, T.label i = none) : Primrec T.label := by
  let row := (range T.size).map T.label
  have ht : Primrec fun i : ℕ => row[i]?.getD none :=
    option_getD.comp (list_getElem?.comp (const _) .id) (const _)
  apply ht.of_eq
  intro i
  by_cases hi : i < T.size
  · simp [row,hi]
  · rw [h i (by omega),getElem?_eq_none (by simp [row];omega)]; rfl

theorem Rules.data_primrec {α : Type} [Primcodable α] (T : Rules α)
    (h : ∀ i ≥ T.size, T.label i = none) : Primrec fun w => (T.parse w).data := by
  have hi : Primrec T.identify := (T.label_primrec h).comp
    ((read_address_primrec _).comp (list_drop.comp (const _) .id))
  exact (Observe.filterMap_primrec hi).comp (Observe.chunks_primrec _)

end Compact

namespace Poly

def halve (z : ℕ × ℕ) := ((z.1+1)/2,z.2+(z.1+1)/2)

theorem halve_iter (k x n : ℕ) : (halve^[k] (x,n)).2 = n + splits k x := by
  induction k generalizing x n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,halve,ih,splits,Nat.add_assoc]

theorem splits_primrec : Primrec₂ splits := by
  have hh : Primrec halve := by
    have he : Primrec fun p : ℕ × ℕ => (p.1+1)/2 :=
      nat_div.comp (nat_add.comp fst (const 1)) (const 2)
    exact he.pair (nat_add.comp snd he)
  have he : Primrec fun z : ℕ × ℕ => (halve^[z.1] (z.2,0)).2 :=
    snd.comp (nat_iterate fst (snd.pair (const 0)) (hh.comp snd).to₂)
  exact (he.of_eq (g := fun z => splits z.1 z.2)
    (by intro z; rw [halve_iter,Nat.zero_add])).to₂

theorem carry_primrec : Primrec carry :=
  (Primrec.eq.comp .id capacity_primrec).decide

theorem amount_primrec : Primrec fun x : ℕ × ℕ × Bool => amount x.1 x.2.1 x.2.2 := by
  have hk : Primrec fun x : ℕ × ℕ × Bool => depth x.1 := Result.ceiling_log_two.comp fst
  have hc : Primrec fun x : ℕ × ℕ × Bool => capacity x.1 := capacity_primrec.comp fst
  exact nat_add.comp
    (nat_add.comp
      (nat_mul.comp (const 28) (nat_add.comp
        (nat_mul.comp (nat_add.comp (nat_mul.comp (const 3) hk) (const 3))
          (nat_add.comp (nat_add.comp fst hc) (const 1))) (const 1)))
      (nat_mul.comp (const 2) (nat_add.comp (nat_add.comp (nat_add.comp hc fst)
        (splits_primrec.comp hk (fst.comp snd))) ((dom_bool Bool.toNat).comp (snd.comp snd)))))
    (nat_mul.comp (const 6) (nat_add.comp (const 1)
      (nat_sub.comp (capacity_primrec.comp (nat_add.comp fst (const 1))) hc)))

theorem apply_three {α β γ δ ε : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Primcodable δ] [Primcodable ε]
    {f : α → β → γ → δ} (hf : Primrec (fun z : α × β × γ => f z.1 z.2.1 z.2.2))
    {a : ε → α} {b : ε → β} {c : ε → γ} (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => f (a x) (b x) (c x) := hf.comp (ha.pair (hb.pair hc))

theorem distance_primrec : Primrec fun z : Bool × ℕ × List Bool => distance z.1 z.2.1 z.2.2 := by
  have hh : Primrec fun w : List Bool => w.headD false :=
    (option_getD.comp list_head? (const false)).of_eq fun _ => headD_eq_head?_getD.symm
  have ht := dom_bool Bool.toNat
  have ha : Primrec fun z : Bool × ℕ × List Bool =>
      amount z.2.1 z.2.2.length (z.2.2.headD false) :=
    apply_three (f := amount) amount_primrec (fst.comp snd) (list_length.comp (snd.comp snd))
      (hh.comp (snd.comp snd))
  unfold distance
  exact nat_sub.comp (nat_add.comp (nat_mul.comp (const 2) (ht.comp fst)) ha)
    (nat_mul.comp (const 2) (ht.comp (carry_primrec.comp (fst.comp snd))))

end Poly

end UTMs.Binary14

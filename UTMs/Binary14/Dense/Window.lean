module

public import UTMs.Binary14.Dense.Book

/-!
# Looking up a whole child

A window shifted by i crosses the end of each group. Its final i bits
come from the next group. Those bits are never read. The final group
borrows from an extra zero interval at the end of the strip.
-/

@[expose] public section

namespace UTMs.Binary14.Dense

open List Compact

namespace Shape

variable (S : Shape)

def Group (y : Mark) (g : ℕ) (w : Bits) : Prop :=
  ∃ u v, Band S.n (y.code S.k g) u ∧ v.length = S.last ∧
    w = u ++ replicate (1+S.jobs g) false ++ v

def Panel (y : Mark) (w : Bits) : Prop :=
  ∃ f : ℕ → Bits, (∀ g < 8, S.Group y g (f g)) ∧ w = (range 8).flatMap f

theorem group_length {y : Mark} {w : Bits} {g : ℕ} (hw : S.Group y g w) :
    w.length = S.width g := by
  obtain ⟨_,_,hu,hv,rfl⟩ := hw
  rw [length_append,length_append,hu.length,Mark.length,length_replicate,hv,width,guard_eq]
  omega

theorem panel_length {y : Mark} {w : Bits} (hw : S.Panel y w) : w.length = S.panel := by
  obtain ⟨f,hf,rfl⟩ := hw
  rw [length_flatMap,panel]
  apply congrArg List.sum
  exact map_congr_left (fun g hg => S.group_length (hf _ (mem_range.mp hg)))

def initialGroup (y : Mark) (g : ℕ) :=
  spread S.n (y.code S.k g) ++ replicate (S.guard g) false

def initial (y : Mark) := (range 8).flatMap (S.initialGroup y)

theorem initial_ok (y : Mark) : S.Panel y (S.initial y) := by
  refine ⟨_,?_,rfl⟩
  intro g _
  refine ⟨_,replicate S.last false,spread_ok S.n_pos _,length_replicate,?_⟩
  rw [initialGroup,guard_eq,replicate_add,append_assoc]

theorem group_of_planes {xs : List Bits} {y : Mark} {g i : ℕ}
    (hx : xs.length = S.n) (hi : i < xs.length) (he : xs[i] = y.code S.k g)
    {r : Bits} (hr : r.length = i) :
    S.Group y g (((planes xs (slots S.k g) ++ replicate (S.guard g) false).drop i) ++ r) := by
  have hh := planes_ok (m := slots S.k g) hi (by rw [he,Mark.length])
    (replicate i false) length_replicate
  rw [he,hx] at hh
  have hl : i ≤ S.last := by rw [hx,n] at hi; omega
  have hg : S.guard g = i+(1+S.jobs g)+(S.last-i) := by rw [guard_eq]; omega
  refine ⟨_,replicate (S.last-i) false ++ r,hh,by rw [length_append,length_replicate,hr]; omega,?_⟩
  rw [hg,replicate_add,replicate_add,← append_assoc,← append_assoc,
    drop_append_of_le_length (by simp only [length_append,length_replicate]; omega),
    drop_append_of_le_length (by simp only [length_append,length_replicate]; omega),
    append_assoc]

end Shape

def window (f : ℕ → Bits) (i j : ℕ) := (f j).drop i ++ (f (j+1)).take i

theorem shift (f : ℕ → Bits) (i m : ℕ) :
    (range m).flatMap f ++ (f m).take i =
      (f 0).take i ++ (range m).flatMap (window f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [range_succ,flatMap_append,flatMap_singleton,flatMap_append,flatMap_singleton,window,
      ← append_assoc,← append_assoc,← ih,append_assoc _ (take _ _) (drop _ _),take_append_drop]

variable {α : Type} (T : Rules α)

def pieces (l g : ℕ) :=
  if g < 8 then (book T).part l g else replicate (last T) false

theorem pieces_length (l g : ℕ) : last T ≤ (pieces T l g).length := by
  rw [pieces]
  split
  · rw [(fits T).part_length]; exact ((book T).shape.width_pos g).le
  · exact length_replicate.ge

theorem strip_window (l i : ℕ) (hi : i ≤ last T) :
    At ((book T).strip l) ((book T).shape.extra+i) ((range 8).flatMap (window (pieces T l) i)) := by
  have he : (range 8).flatMap ((book T).part l) = (range 8).flatMap (pieces T l) := by
    simp only [flatMap_def]
    apply congrArg List.flatten
    apply map_congr_left
    intro g hg
    rw [pieces,ite_eq_left (mem_range.mp hg)]
  have hs := shift (pieces T l) i 8
  have ht := congrArg (· ++ (pieces T l 8).drop i) hs
  rw [append_assoc,take_append_drop,show pieces T l 8 = replicate (book T).last false from rfl] at ht
  rw [Book.strip,he,append_assoc,ht]
  refine ⟨replicate (book T).shape.extra false ++ (pieces T l 0).take i,(replicate (book T).last false).drop i,?_,?_⟩
  · simp only [append_assoc]
  · rw [length_append,length_replicate,length_take,Nat.min_eq_left (hi.trans (pieces_length T l 0))]

theorem lookup (x : α) {q t : ℕ} (hq : q < 4) (ht : t < (T.out x q).length) :
    let l := select (T.move x) (grid q t)
    let i := last T-T.number x
    ∃ w, (book T).shape.Panel (mark T (T.out x q)[t]) w ∧
      At ((book T).strip l) ((book T).shape.extra+i) w := by
  let l := select (T.move x) (grid q t)
  let i := last T-T.number x
  have hi : i ≤ last T := Nat.sub_le _ _
  refine ⟨_,⟨_,?_,rfl⟩,strip_window T l i hi⟩
  intro g hg
  have hj : i < (answers T l g).length := by
    rw [answers_length]; exact Nat.lt_succ_of_le hi
  have he : (answers T l g)[i] = (mark T (T.out x q)[t]).code (book T).shape.k g := by
    simp only [answers,entries,getElem_map,getElem_range]
    change column _ _ (ask T (select (T.move x) (grid q t)) (last T-T.number x)) = _
    rw [ask_eq T x hq ht]; rfl
  rw [window,pieces,ite_eq_left hg,Book.part,body_eq]
  apply Shape.group_of_planes _ (answers_length T _ _) hj he
  rw [length_take,Nat.min_eq_left (hi.trans (pieces_length T l _))]

end UTMs.Binary14.Dense

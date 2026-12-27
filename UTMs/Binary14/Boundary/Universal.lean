module

public import UTMs.Binary14.Boundary.Compare

/-!
# One input and one output convention for twenty-four tables

For the three fixed words the true gap always has remainder three
modulo four. The extra turns change a single fixed measurement by
at most two cells in one direction or one in the other.
-/

@[expose] public section

namespace UTMs.Binary14.Boundary

open List State StateTransition Watch Result

theorem encoded {α : Type} [DecidableEq α] (T : Counter.Table α) (n : ℕ)
    (c : Counter.Cfg α) : Input (Encoding.word T n c) :=
  Input.start (u := Encoding.program T) (packed_ne_nil (Words.program_size T.program_cost))
    (xs := Encoding.payload T c) (Words.valid_data _ _) (T.cells*n+1)

theorem fixed_input (k : ℕ) : Input (Fixed.input k) := by
  have he := Fixed.load_word (Fixed.bits k)
  rw [Fixed.number_bits] at he
  rw [← he]
  exact encoded _ _ _

theorem fixed_complete (p : Choice) :
    REComplete (fun k => Halts (select p).step (Binary.input L (Fixed.input k))) := by
  have he : (fun k => Halts (select p).step (Binary.input L (Fixed.input k))) =
      (fun k => Halts machine.step (Binary.input L (Fixed.input k))) :=
    funext fun k => propext (equivalent p (fixed_input k))
  rw [he]
  exact Fixed.complete

def restore (n : ℕ) := 4 * ((n-1)/4) + 3

theorem restore_primrec : Primrec restore := by
  open Primrec in
    exact nat_add.comp (nat_mul.comp (const 4)
      (nat_div.comp (nat_sub.comp .id (const 1)) (const 4))) (const 3)

theorem error (p : Mode) (t : Tape Bool) (h : read p t % 4 = 3) :
    gap t ≤ read p t + 1 ∧ read p t ≤ gap t + 2 := by
  match p with
  | none | some (.past _) => simp only [read,stopBit,extra, Bool.false_eq_true,↓reduceIte]; omega
  | some (.tip _ _) =>
    rcases t with ⟨l,b,r⟩
    match l with
    | [] | false :: _ => simp [read,stopBit] at h
    | true :: _ => simp [gap,read,stopBit,takeWhile_cons_of_pos]; omega

theorem shape {k : ℕ} {y : Config} (hy : y ∈ eval machine.step (Binary.input L (Fixed.input k))) :
    gap y.tape % 4 = 3 := by
  have hh : Halts Fixed.source.step (Fixed.load (Fixed.bits k)) := by
    rw [← Repeat.halts_iff,Fixed.load_word,Fixed.number_bits]
    exact Part.dom_iff_mem.mpr ⟨y,hy⟩
  obtain ⟨d,hd,hs⟩ := UTMs.halts_iff.mp hh
  obtain ⟨t,ht⟩ := runFor_of_reaches hd
  obtain ⟨z,hz,hg⟩ := Fixed.output_length ht hs
  rw [Fixed.number_bits] at hz
  have he := Part.mem_unique hy hz
  rw [he,hg]
  simp only [Fixed.finalGap]
  omega

variable (p : Choice)

theorem restore_correct {k : ℕ} {x : Config}
    (hx : x ∈ eval (select p).step (Binary.input L (Fixed.input k))) :
    restore (gap x.tape) = read (mode p) x.tape := by
  have hg : read (mode p) x.tape ∈ (eval machine.step (Binary.input L (Fixed.input k))).map
      (fun z => id (gap z.tape)) := by
    rw [← same_result p (fixed_input k) id]
    exact (Part.mem_map_iff _).mpr ⟨_,hx,rfl⟩
  obtain ⟨y,hy,he⟩ := (Part.mem_map_iff _).mp hg
  change gap y.tape = _ at he
  have hm := shape hy
  rw [he] at hm
  have := error (mode p) x.tape hm
  unfold restore
  omega

theorem uniform (k : ℕ) (f : ℕ → ℕ) :
    (eval (select p).step (Binary.input L (Fixed.input k))).map
        (fun x => f (restore (gap x.tape))) =
      (eval machine.step (Binary.input L (Fixed.input k))).map (fun x => f (gap x.tape)) := by
  rw [← same_result p (fixed_input k) f]
  apply Part.ext
  intro n
  rw [Part.mem_map_iff,Part.mem_map_iff]
  constructor <;> rintro ⟨x,hx,rfl⟩ <;> exact ⟨x,hx,by rw [restore_correct p hx]⟩

/-- Neither the input nor either readout needs the table index. -/
theorem interpreter :
    ∃ (count : ℕ → ℕ → ℕ) (out outD : ℕ → ℕ),
      Primrec₂ count ∧ Primrec out ∧ Primrec outD ∧ ∀ (choice : Choice) i n,
        let start := Binary.input L (Fixed.input (count i n))
        let answer := (Denumerable.ofNat Nat.Partrec.Code i).eval n
        (eval (select choice).step start).map (fun z => out (gap z.tape)) = answer ∧
        (tally (select choice).step start).map outD = answer := by
  obtain ⟨k,d,e,hk,hd,he,h⟩ := Route.interpreter
  refine ⟨k,d ∘ restore,e,hk,hd.comp restore_primrec,he,?_⟩
  intro r i n
  have ht := h (.ll .viaC) i n
  rw [Route.original] at ht
  exact ⟨(uniform r (k i n) d).trans ht.1,
    (congrArg (Part.map e) (same_tally r (fixed_input (k i n)))).trans ht.2⟩

end UTMs.Binary14.Boundary

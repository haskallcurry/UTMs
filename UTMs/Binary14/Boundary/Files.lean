module

public import UTMs.Binary14.Boundary.Universal
public import UTMs.Binary14.Dense.Effective

/-!
# Executing dense files on every table

For the numerical compiler the initial bias can be two modulo four.
In that case use the scanned symbol as well as a single length.
-/

@[expose] public section

namespace UTMs.Binary14.Boundary

open List State StateTransition Watch
open Result (gap answer)

theorem framed {α : Type} [Nonempty α] {T : Compact.Rules α} (P : Compact.Frame T)
    (g : ℕ) (c : Counter.Cfg α) : Input (P.input g c) :=
  Input.start P.store_ne_nil (xs := P.payload c) (Compact.physical_valid _) (g+1)

def adjust (b : Bool) (n : ℕ) := bif b then n+2 else n - (n+1)%2

def lengthAtHalt (t : Tape Bool) := adjust t.read (gap t)

theorem adjust_primrec : Primrec₂ adjust := by
  open Primrec in
    exact .cond .fst (nat_add.comp .snd (const 2))
      (nat_sub.comp .snd (nat_mod.comp (nat_add.comp .snd (const 1)) (const 2)))

theorem adjust_ok {p : Mode} {t : Tape Bool} (hs : t.read = stopBit p)
    (hl : 3 ≤ read p t) (ho : read p t % 2 = 1) :
    lengthAtHalt t = read p t := by
  rw [lengthAtHalt,hs]
  match p with
  | none | some (.past _) =>
    simp only [read,stopBit,extra,adjust, Bool.cond_false, Bool.false_eq_true,↓reduceIte] at *
    omega
  | some (.tip _ _) =>
    rcases t with ⟨l,b,r⟩
    match l with
    | [] | false :: _ => simp [read,stopBit] at hl
    | true :: _ => simp [gap,read,adjust,stopBit,takeWhile_cons_of_pos]

variable (p : Choice)

theorem on_file {w : Bits} (hw : Input w)
    (h : ∀ x ∈ eval machine.step (Binary.input L w), 3 ≤ gap x.tape ∧ gap x.tape % 2 = 1) :
    (eval (select p).step (Binary.input L w)).map (fun c => lengthAtHalt c.tape) =
      (eval machine.step (Binary.input L w)).map (fun c => gap c.tape) := by
  have he := same_result p hw id
  refine Eq.trans ?_ he
  have eq {x : Config} (hx : x ∈ eval (select p).step (Binary.input L w)) :
      lengthAtHalt x.tape = id (read (mode p) x.tape) := by
    have hg : read (mode p) x.tape ∈ (eval machine.step (Binary.input L w)).map
        (fun z => id (gap z.tape)) := by
      rw [← he]
      exact (Part.mem_map_iff _).mpr ⟨_,hx,rfl⟩
    obtain ⟨y,hy,hy'⟩ := (Part.mem_map_iff _).mp hg
    change gap y.tape = _ at hy'
    have hh := h y hy
    rw [hy'] at hh
    exact adjust_ok ((instruction _ _).mp (mem_eval.mp hx).2).2 hh.1 hh.2
  apply Part.ext
  intro n
  rw [Part.mem_map_iff,Part.mem_map_iff]
  constructor <;> rintro ⟨x,hx,rfl⟩ <;> exact ⟨x,hx,by rw [eq hx]⟩

theorem suffix_size {Q : Type} (c : Binary.Config Q) : Compact.letters c % 2 = 0 := by
  have hh : 2 ≤ Compact.middleSize c := by rw [Compact.middleSize]; omega
  have hk := Nat.le_pow_clog (show 1 < 2 by decide) (Compact.middleSize c)
  rw [Compact.letters]
  cases he : Nat.clog 2 (Compact.middleSize c) with
  | zero => rw [he,Nat.pow_zero] at hk; omega
  | succ k => rw [Nat.pow_succ]; omega

theorem odd_gap {α : Type} {T : Compact.Rules α} (P : Compact.Frame T) (k b : ℕ)
    (hb : b % 2 = 0) :
    3 ≤ b + (4*k+3)*39*2^P.scale + 3 ∧ (b + (4*k+3)*39*2^P.scale + 3) % 2 = 1 := by
  rw [← P.scale_eq,Nat.mul_left_comm ((4*k+3)*39) 2]
  omega

variable {Q : Type} (M : Binary.Machine Q) (c : Binary.Config Q)

open Dense.Numeric in
theorem file_universal [DecidableEq Q] :
    (eval (select p).step (Binary.input L (file M c))).map
      (fun z => Compact.readGap (lengthAtHalt z.tape)) = (eval M.step c).map answer := by
  have hw : Input (file M c) :=
    (framed (Dense.Numeric.layout M) _ _).pad (padding M c)
  have he := Dense.Numeric.file_universal M c (.ll .viaC)
  rw [Route.original] at he
  refine Eq.trans ?_ he
  change Part.map (Compact.readGap ∘ fun z : Config => lengthAtHalt z.tape) _ =
    Part.map (Compact.readGap ∘ fun z : Config => gap z.tape) _
  rw [← Part.map_map,← Part.map_map]
  apply congrArg (Part.map Compact.readGap)
  apply on_file p hw
  intro x hx
  have hh := Dense.Numeric.halts M c (.ll .viaC)
  rw [Route.original] at hh
  obtain ⟨d,hd,hs⟩ := UTMs.halts_iff.mp (hh.mp hx.choose)
  obtain ⟨t,ht⟩ := runFor_of_reaches hd
  have hz := (result M c (.ll .viaC) ht hs).1.1
  rw [Route.original,Part.eq_some_iff.mpr hx,Part.map_some] at hz
  have hg := Part.some_inj.mp hz
  rw [hg]
  apply odd_gap (Dense.Numeric.layout M)
  rw [Compact.bias]
  split
  · exact suffix_size _
  · rw [Nat.mul_right_comm _ 156]
    omega

open Dense in
theorem decision {α : Type} (D : Decision M α) :
    (eval (select p).step (Binary.input L (D.file c))).map
      (fun z => Poly.read (lengthAtHalt z.tape)) = (eval M.step c).map (fun z => z.tape.read) ∧
    (tally (select p).step (Binary.input L (D.file c))).map Poly.readD =
      (eval M.step c).map (fun z => z.tape.read) := by
  have hw : Input (D.file c) := (framed D.layout 0 _).pad (D.padding c)
  have he := D.file_universal c (.ll .viaC)
  rw [Route.original] at he
  refine ⟨Eq.trans ?_ he.1,(congrArg (Part.map Poly.readD) (same_tally p hw)).trans he.2⟩
  change Part.map (Poly.read ∘ fun z : Config => lengthAtHalt z.tape) _ =
    Part.map (Poly.read ∘ fun z : Config => gap z.tape) _
  rw [← Part.map_map,← Part.map_map]
  apply congrArg (Part.map Poly.read)
  apply on_file p hw
  intro x hx
  have hh := D.file_halts c (.ll .viaC)
  rw [Route.original] at hh
  obtain ⟨d,hd,hs⟩ := UTMs.halts_iff.mp (hh.mp hx.choose)
  obtain ⟨t,ht⟩ := runFor_of_reaches hd
  obtain ⟨k,_,_,hk⟩ := D.complete ht hs
  have hz := (D.measures c (.ll .viaC) hk).1
  rw [Route.original,Part.eq_some_iff.mpr hx,Part.map_some] at hz
  rw [Part.some_inj.mp hz]
  simpa only [Nat.zero_add, Poly.finalGap] using odd_gap D.layout k 0 rfl

/-- The dense byte writer, one decoder and the same translation
of the argument work for every table in the family. -/
theorem file_interpreter :
    ∃ (Q : Type) (N : Binary.Machine Q) (_ : DecidableEq Q) (q : Q)
      (w : ℕ → ℕ → Bits) (out : ℕ → ℕ),
      Primrec₂ (fun i n => Dense.Numeric.file N (Binary.input q (w i n))) ∧ Primrec out ∧
      ∀ (choice : Choice) i n,
        (eval (select choice).step
          (Binary.input L (Dense.Numeric.file N (Binary.input q (w i n))))).map
          (fun z => out (lengthAtHalt z.tape)) =
          (Denumerable.ofNat Nat.Partrec.Code i).eval n := by
  classical
  obtain ⟨Q,N,q,w,d,hw,hd,he⟩ := Result.Stack.of_partrec universalEval_partrec
  refine ⟨Q,N,inferInstance,q,fun i n => w (Nat.pair i n),d ∘ Compact.readGap,
    (Dense.Numeric.file_primrec N q).comp₂ (hw.comp₂ Primrec₂.natPair),
    hd.comp Compact.read_primrec,?_⟩
  intro r i n
  have ht := he (Nat.pair i n)
  rw [universalEval,Nat.unpair_pair] at ht
  change Part.map (d ∘ fun z : Config => Compact.readGap (lengthAtHalt z.tape)) _ = _
  rw [← Part.map_map,file_universal,Part.map_map,ht]

end UTMs.Binary14.Boundary

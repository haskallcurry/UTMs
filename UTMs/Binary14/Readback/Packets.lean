module

public import UTMs.Binary14.Readback.Address
public import UTMs.Binary14.Routes.Monitor

/-!
# Decoding entire packet queues

D0 counts provide a physical sampling convention. At each complete
program period, read the cells strictly to the right of the head.
Ignore trailing blanks, split the rest into packets, and keep the
length of the short final piece to recover the four-position counter.
The initial sample also skips the program and delimiter.
-/

@[expose] public section

namespace UTMs.Binary14.Compact.Rules

open List State Watch
open Observe (chunks chunks_cons chunks_short trim trim_valid trim_blanks)

variable {α : Type} (T : Rules α)

def parse (w : Bits) : Counter.Cfg α :=
  ⟨w.length % T.cells / (2*T.unitSize),(chunks T.cells w).filterMap T.identify⟩

def measure (p : Route) (w : Bits) (k : ℕ) : Part (Counter.Cfg α) :=
  if k = 0 then Part.some (T.parse (trim (w.drop (2^(T.depth+1)+4))))
  else (monitor p.tm.step (k*2^T.depth) (Binary.input L w)).map
    (fun s => T.parse (trim s.tape.right))

variable {T} {c d : Counter.Cfg α} {x y : Bits} {q : ℕ}

theorem parse_packed {xs : List α} (h : T.Packed xs x)
    (hy : y.length = q*T.unitSize) (hq : q < 4) :
    T.parse (physical (x ++ y)) = ⟨q,xs⟩ := by
  have he : T.cells = 4*(2*T.unitSize) := by rw [cells,unitSize]; omega
  have hu : 0 < 2*T.unitSize := Nat.mul_pos (by decide) (Nat.mul_pos (by decide) T.h_pos)
  induction h with
  | nil =>
    have hm : (physical y).length = q*(2*T.unitSize) := by
      rw [physical_length,hy,Nat.mul_left_comm 2]
    have hl : (physical y).length < T.cells := by
      rw [he,hm]; exact Nat.mul_lt_mul_of_pos_right hq hu
    rw [nil_append,parse,chunks_short hl,Nat.mod_eq_of_lt hl,hm,Nat.mul_div_cancel _ hu]
    rfl
  | @cons a xs p rest hp _ ih =>
    change T.Packet a p at hp
    have hl : (physical p).length = T.cells := by
      rw [physical_length,hp.1,period,cells]; omega
    rw [append_assoc,physical_append,parse,length_append,hl,Nat.add_mod_left,
      chunks_cons hl (by omega),filterMap_cons,identify_ok hp]
    exact congrArg (fun z : Counter.Cfg α => (⟨z.pos,a :: z.data⟩ : Counter.Cfg α)) ih

theorem parse_suffix {g : ℕ} {u : Config} (h : T.Timed g c u) :
    T.parse (trim (Result.suffix u)) = c := by
  obtain ⟨hq,u,v,t,hu,hv,rfl⟩ := h
  change T.parse (trim (((queue (g+2) (physical (u ++ v))).dropWhile id).tail)) = _
  rw [Result.suffix_queue,show [false] = replicate 1 false from rfl,trim_blanks,trim_valid (physical_valid _)]
  exact parse_packed hu hv hq

variable [Nonempty α]

theorem measure_zero (p : Route) (hq : c.pos < 4) :
    T.measure p (T.input 0 c) 0 = Part.some c := by
  rw [measure,ite_eq_left rfl,input,← T.program_cells,← drop_drop,drop_left]
  exact congrArg Part.some (parse_suffix (T.timed 0 c hq))

theorem measure_ok (p : Route) (hq : c.pos < 4) {k : ℕ}
    (h : runFor T.tick k c = some d) :
    T.measure p (T.input 0 c) k = Part.some d := by
  by_cases hk : k = 0
  · subst k; cases h; exact measure_zero p hq
  obtain ⟨u,hu,_,s,hs,hr,_⟩ := (T.timed 0 _ hq).span_many (by omega) h
  have hm := Route.same_monitor (fun z => T.parse (trim z))
    (by intro w n; rw [trim_blanks]) p (k*2^T.depth) (Binary.input L (T.input 0 c)).tape
  rw [measure,ite_eq_right hk]
  refine hm.trans ?_
  change (watch (k*2^T.depth) (Binary.input L (T.input 0 c))).map _ = _
  rw [T.first_event _ _ (Nat.mul_pos (by omega) (Nat.two_pow_pos _)),
    Part.eq_some_iff.mpr hs,Part.map_some,hr,parse_suffix hu]

end UTMs.Binary14.Compact.Rules

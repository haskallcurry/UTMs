module

public import UTMs.Binary14.Result.Stop

/-!
# Exact cost of termination

The head of the final row is an unmarked stop. Every block is short.
Only the number of marks and the incoming phase affect the cost beyond
the fixed 360 operations per letter.
-/

@[expose] public section

namespace UTMs.Binary14.Result

open List Counter
open Expansion (phase)

variable {α : Type}

def marks (es : List (Entry α)) := (es.filter Entry.marked).length

theorem marks_cons (e : Entry α) (es : List (Entry α)) :
    marks (e :: es) = e.marked.toNat + marks es := by
  rw [marks, filter_cons]
  cases e.marked <;> simp [marks, Nat.add_comm]

def Short (es : List (Entry α)) := ∀ e ∈ es, e.long = false

theorem row_length {es : List (Entry α)} (h : Short es) :
    (row es).length = 18 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [row, flatMap_cons, length_append, length_block, size_first, h e mem_cons_self, ← row,
      ih (fun x hx => h x (mem_cons_of_mem _ hx)), length_cons]
    rw [Bool.toNat_false]; omega

variable (G : Genera.Grammar α) (mark : α → Bool) [DecidableEq α]

theorem break_tail (p : Bool) {es : List (Entry α)} (hs : Short es) (hn : G.stop ∉ letters es) :
    ∃ ys, Pass (table G mark) (off p) (row es) ys (off p) ∧ Delays ys ∧
      total ys = 342*es.length + 2*marks es := by
  induction es with
  | nil => exact ⟨[], .nil _, fun x hx => (not_mem_nil hx).elim, rfl⟩
  | cons e es ih =>
    change G.stop ∉ e.letter :: letters es at hn
    rw [mem_cons, not_or] at hn
    obtain ⟨ys, hu, hv, hw⟩ := ih (fun x hx => hs x (mem_cons_of_mem _ hx)) hn.2
    have hh := break_block G mark e p false (hs e mem_cons_self) (by simp [Ne.symm hn.1])
    refine ⟨_, hh.append hu, delays_append (payments_delays _ _ _) hv, ?_⟩
    rw [total_append, total_payments, hw, length_cons, marks_cons]
    cases e.marked <;> simp only [outSize, extra, Bool.false_eq_true, ↓reduceIte,
      Bool.toNat_false, Bool.toNat_true] <;> omega

theorem terminate (p : Bool) {e : Entry α} {es : List (Entry α)}
    (hs : Short (e :: es)) (he : e.letter = G.stop) (hm : e.marked = false)
    (hn : G.stop ∉ letters es) :
    runFor (table G mark).tick (360*(e :: es).length + (2*marks (e :: es) + p.toNat))
      ⟨phase p, row (e :: es)⟩ = some ⟨17, []⟩ := by
  obtain ⟨ys, hu, hv, hw⟩ := break_tail G mark p (fun x hx => hs x (mem_cons_of_mem _ hx)) hn
  have hh := break_block G mark e p true (hs e mem_cons_self) (by simp [he])
  have hr := (hh.append hu).turn_exact
  change runFor (table G mark).tick (row (e :: es)).length ⟨phase p, row (e :: es)⟩ =
    some ⟨off p, _⟩ at hr
  rw [row_length hs] at hr
  rw [show 360*(e :: es).length + (2*marks (e :: es) + p.toNat) =
    18*(e :: es).length + (342*(e :: es).length + (2*marks (e :: es) + p.toNat)) by omega,
    runFor_add, hr, Option.bind_some]
  apply drain G mark (delays_append (payments_delays _ _ _) hv) (Nat.mod_lt _ (by decide))
  rw [total_append, total_payments, hw, marks_cons, hm, Bool.toNat_false, length_cons]
  have hfee : off p + (18 * outSize p true + (extra p true false).val) = 359 + p.toNat := by
    cases p <;> decide
  unfold off at hfee
  omega

end UTMs.Binary14.Result

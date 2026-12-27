module

public import UTMs.Binary14.Result.Pass
public import UTMs.Binary14.Tiles

/-!
# Exactly 496 packet operations per letter in a generation

The first two passes together cost 37 operations per letter. Each of
the remaining passes costs its current block length, from 19 to 35.
-/

@[expose] public section

namespace UTMs.Binary14

namespace Counter.Pass

open List

variable {α : Type} {T : Table α} {q r : ℕ} {u v : List α}

theorem run_exact (h : Pass T q u v r) (xs : List α) :
    runFor T.tick u.length ⟨q, u ++ xs⟩ = some ⟨r, xs ++ v⟩ := by
  induction h generalizing xs with
  | nil => rw [append_nil]; rfl
  | @cons q r x u v h ih =>
    rw [length_cons, cons_append, runFor, Table.tick, Option.bind_some, append_assoc,
      ← append_assoc xs]
    exact ih _

theorem turn_exact (h : Pass T q u v r) :
    runFor T.tick u.length ⟨q, u⟩ = some ⟨r, v⟩ := by
  simpa only [append_nil, nil_append] using h.run_exact []

end Counter.Pass

namespace Result

open List Counter
open Expansion (phase)

variable {α : Type} (G : Genera.Grammar α) (mark : α → Bool)

def letters (es : List (Entry α)) := es.map Entry.letter

@[simp] theorem length_letters (es : List (Entry α)) :
    (letters es).length = es.length := length_map _

theorem spawn_letters (p : Bool) (xs : List α) :
    letters (spawn G mark p xs) = Genera.next G p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [spawn, Genera.next_cons, ← ih]; rfl

theorem spawn_length (p : Bool) (xs : List α) : (spawn G mark p xs).length = 2*xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => rw [spawn, length_cons, length_cons, ih, length_cons]; omega

variable [DecidableEq α]

theorem prepare (es : List (Entry α)) (p : Bool) (hx : G.stop ∉ letters es) :
    Pass (table G mark) (phase p) (row es) (es.flatMap (block true)) (phase p) ∧
    Pass (table G mark) (phase p) (es.flatMap (block true)) ((letters es).flatMap (group 19))
      (phase p) ∧
    (row es).length + (es.flatMap (block true)).length = 37*es.length := by
  induction es with
  | nil => exact ⟨.nil _, .nil _, rfl⟩
  | cons e es ih =>
    change G.stop ∉ e.letter :: letters es at hx
    rw [mem_cons, not_or] at hx
    obtain ⟨hu, hv, hl⟩ := ih hx.2
    have h₁ := pass_small G mark e p false (Ne.symm hx.1)
    have h₂ := pass_small G mark e p true (Ne.symm hx.1)
    rw [size_mid] at h₁
    rw [size_last] at h₂
    refine ⟨h₁.append hu, h₂.append hv, ?_⟩
    rw [row, flatMap_cons, flatMap_cons, ← row, length_append, length_append, length_block,
      length_block, length_cons]
    have := combined e.long
    omega

theorem grow_all (xs : List α) (p : Bool) {n : ℕ} (h : 19 ≤ n) (hn : n < 35) :
    Pass (table G mark) (phase p) (xs.flatMap (group n)) (xs.flatMap (group (n+1)))
      (phase p) := by
  induction xs with
  | nil => exact .nil _
  | cons x xs ih => exact (grow G mark x p h hn).append ih

theorem split_all (xs : List α) (p : Bool) :
    Pass (table G mark) (phase p) (xs.flatMap (group 35)) (row (spawn G mark p xs))
      (phase (Genera.advance G p xs)) := by
  induction xs generalizing p with
  | nil => exact .nil _
  | cons x xs ih =>
    have h := (split_block G mark x p).append (ih (p ^^ G.width x))
    rw [append_assoc] at h
    exact h

def cost (n : ℕ) : ℕ :=
  if n < 35 then n + cost (n+1) else 35
termination_by 35-n
decreasing_by omega

theorem cost_19 : cost 19 = 459 := by decide +kernel

theorem expand_all (xs : List α) (p : Bool) {n : ℕ} (h : 19 ≤ n) (hn : n ≤ 35) :
    runFor (table G mark).tick (cost n * xs.length) ⟨phase p, xs.flatMap (group n)⟩ =
      some ⟨phase (Genera.advance G p xs), row (spawn G mark p xs)⟩ := by
  by_cases he : n = 35
  · subst n
    have hs := (split_all G mark xs p).turn_exact
    rw [uniform_length (fun x => length_group 35 x)] at hs
    rw [cost, ite_eq_right (by decide)]
    exact hs
  have hs := (grow_all G mark xs p h (show n < 35 by omega)).turn_exact
  rw [uniform_length (fun x => length_group n x)] at hs
  rw [cost, ite_eq_left (by omega), Nat.add_mul, runFor_add, hs, Option.bind_some]
  exact expand_all xs p (by omega) (by omega)
termination_by 35-n
decreasing_by omega

theorem generation (es : List (Entry α)) (p : Bool) (hx : G.stop ∉ letters es) :
    runFor (table G mark).tick (496*es.length) ⟨phase p, row es⟩ =
      some ⟨phase (Genera.advance G p (letters es)), row (spawn G mark p (letters es))⟩ := by
  obtain ⟨h₁, h₂, hc⟩ := prepare G mark es p hx
  have hs := expand_all G mark (letters es) p (n := 19) le_rfl (by decide)
  rw [cost_19, length_letters] at hs
  rw [show 496*es.length = ((row es).length + (es.flatMap (block true)).length) +
     459*es.length by omega, runFor_add, runFor_add, h₁.turn_exact, Option.bind_some,
     h₂.turn_exact, Option.bind_some]
  exact hs

end Result

end UTMs.Binary14

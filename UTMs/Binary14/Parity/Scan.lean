module

public import UTMs.Binary14.Parity.Grow

/-!
# Scan a whole row and broadcast the final parity

The first pass annotates each letter with the parity on entry. The
second pass broadcasts the parity on exit. The third normalizes the
group width. Each temporary wrap slot is consumed exactly twice.
-/

@[expose] public section

namespace UTMs.Binary14.Parity.Gate

open List
open Compact (phase pass pass_append pass_turn)

variable {α : Type} (G : Gate α)

def scanFrom : Bool → List α → Bool × List (α × Bool)
  | b, [] => (b,[])
  | b, x :: xs =>
    let r := scanFrom (b ^^ G.signal x) xs
    (r.1,(x,b)::r.2)

def out (p : Bool) (x : α × Bool) := G.emit x.1 x.2 p

def results (p : Bool) (ys : List (α × Bool)) := ys.map (G.out p)

def waiting (ys : List (α × Bool)) := ys.flatMap fun x => G.held x.1 x.2

def broadcast (p : Bool) (ys : List (α × Bool)) := ys.flatMap fun x => G.marked x.1 x.2 p

def groups (p : Bool) (ys : List (α × Bool)) (k : Fin 4) :=
  ys.flatMap fun x => G.group x.1 x.2 p k

def initial (b : Bool) (xs : List α) : Counter.Cfg (Slot α) := ⟨phase b,xs.flatMap start⟩

theorem initial_size (xs : List α) : (xs.flatMap start).length = 4*xs.length :=
  by apply Counter.uniform_length; intro x; rfl

theorem scan_size {xs : List α} {ys : List (α × Bool)} {b p : Bool}
    (h : G.scanFrom b xs = (p,ys)) : ys.length = xs.length := by
  induction xs generalizing b ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [scanFrom] at h
    cases he : G.scanFrom (b ^^ G.signal x) xs with
    | mk r zs =>
      rw [he] at h
      cases h
      rw [length_cons,length_cons,ih he]

theorem waiting_size (ys : List (α × Bool)) (p : Bool) :
    (G.waiting ys).length ≤ 5*ys.length ∧ (G.broadcast p ys).length = (G.waiting ys).length := by
  induction ys with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | cons y ys ih =>
    rw [waiting, broadcast, flatMap_cons, flatMap_cons, length_append, length_append,
      ← waiting, ← broadcast,length_cons]
    have h : (G.held y.1 y.2).length ≤ 5 ∧
        (G.marked y.1 y.2 p).length = (G.held y.1 y.2).length := by
      unfold held marked wider
      cases over y.2 (G.signal y.1) <;> simp
    omega

/-- Every pair of true signals causes one wrap. A parity bit which
has not yet wrapped is carried into the next group. -/
theorem wait_count {xs : List α} {ys : List (α × Bool)} {b p : Bool}
    (h : G.scanFrom b xs = (p,ys)) :
    2*(G.waiting ys).length + p.toNat =
      8*xs.length + (xs.map G.signal).count true + b.toNat := by
  induction xs generalizing b ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [scanFrom] at h
    cases he : G.scanFrom (b ^^ G.signal x) xs with
    | mk r zs =>
      rw [he] at h
      cases h
      have ht := ih he
      rw [waiting,flatMap_cons,length_append,← waiting,length_cons,map_cons,count_cons]
      cases b <;> cases hx : G.signal x <;>
        simp [held,wider,over,hx] at ht ⊢ <;> omega

variable [DecidableEq α]

theorem pass_scan {xs : List α} {ys : List (α × Bool)} {b p : Bool}
    (h : G.scanFrom b xs = (p,ys)) :
    pass G.rules (phase b) (xs.flatMap start) = (phase p,G.waiting ys) := by
  induction xs generalizing b ys with
  | nil => cases h; rfl
  | cons x xs ih =>
    rw [scanFrom] at h
    cases he : G.scanFrom (b ^^ G.signal x) xs with
    | mk r zs =>
      rw [he] at h
      cases h
      exact pass_append (G.pass_start x b) (ih he)

theorem pass_groups {β : Type} {q : ℕ} (f g : β → List (Slot α)) (xs : List β)
    (h : ∀ x ∈ xs, pass G.rules q (f x) = (q,g x)) :
    pass G.rules q (xs.flatMap f) = (q,xs.flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact pass_append (h x mem_cons_self) (ih fun y hy => h y (mem_cons_of_mem _ hy))

theorem prepare {xs : List α} {ys : List (α × Bool)} {b p : Bool}
    (h : G.scanFrom b xs = (p,ys)) :
    ∃ n, 4*xs.length ≤ n ∧ n ≤ 14*xs.length ∧ n%2 = 0 ∧
      n + p.toNat = 12*xs.length + (xs.map G.signal).count true + b.toNat ∧
      runFor G.rules.tick n (initial b xs) = some ⟨phase p,G.groups p ys 0⟩ := by
  have h₁ := pass_turn (G.pass_scan h)
  have h₂ : pass G.rules (phase p) (G.waiting ys) = (phase p,G.broadcast p ys) :=
    G.pass_groups _ _ ys fun _ _ => G.pass_held _ _ _
  have h₃ : pass G.rules (phase p) (G.broadcast p ys) = (phase p,G.groups p ys 0) :=
    G.pass_groups _ _ ys fun _ _ => G.pass_marked _ _ _
  have hl := G.waiting_size ys p
  have hs := G.scan_size h
  have hx := initial_size xs
  have hw := G.wait_count h
  refine ⟨(xs.flatMap start).length + (G.waiting ys).length + (G.broadcast p ys).length,
    by omega,by omega,by omega,by omega,?_⟩
  rw [initial,runFor_add,runFor_add,h₁,Option.bind_some,pass_turn h₂,Option.bind_some,pass_turn h₃]

end UTMs.Binary14.Parity.Gate

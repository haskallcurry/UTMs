module

public import UTMs.Binary13.Push
public import UTMs.Binary14.Solo.Controller

/-!
# Counts modulo four from two parity scans

The second scan signals exactly at a marked record with an odd
number of earlier marks. These are precisely the carries out of
the low bit of a two-bit counter.
-/

@[expose] public section

namespace UTMs.Binary13.Modulo

open List Binary14

def val (b c : Bool) := b.toNat+2*c.toNat

theorem inc (b c d : Bool) :
    val (b ^^ d) (c ^^ (b && d)) = (val b c + d.toNat)%4 := by
  cases b <;> cases c <;> cases d <;> rfl

variable {α β σ : Type}

def carry (f : α → Bool) (x : α × Bool) := x.2 && f x.1

def read (g : α → ℕ → β) (y : (α × Bool) × Bool) := g y.1.1 (val y.1.2 y.2)

theorem split (f : α → Bool) (g : α → ℕ → β) (b c : Bool) (xs : List α) :
    let l := Parity.scan f b xs
    let h := Parity.scan (carry f) c l.2
    val l.1 h.1 = (val b c+Parity.marks f xs)%4 ∧
      h.2.map (read g) = Solo.scanFrom f g (val b c) xs := by
  induction xs generalizing b c with
  | nil => cases b <;> cases c <;> exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    have h := ih (b ^^ f x) (c ^^ (b && f x))
    simp only [Parity.scan,carry,Parity.marks_cons,map_cons,Solo.scanFrom] at *
    rw [h.1,h.2,inc]
    exact ⟨by omega,rfl⟩

def zero (x : α) := (x,false)

variable (C : Solo.Controller σ α)

def convert : Controller (σ × Option Bool) (α × Bool) where
  stop u := u.2.isNone && (C.stop u.1).isSome
  signal u x := match u.2 with
    | none => C.signal u.1 x.1
    | some _ => carry (C.signal u.1) x
  edit u x q p := match u.2 with
    | none => (x.1,q)
    | some t => zero (C.edit u.1 x.1 (val x.2 q) (val t p))
  next u p := match u.2 with
    | none => (u.1,some p)
    | some t => (C.next u.1 (val t p),none)
  push u p := match u.2 with
    | none => none
    | some t => (C.push u.1 (val t p)).map zero

theorem low (s : σ) (xs : List α) :
    let v := Parity.scan (C.signal s) false xs
    (convert C).step (s,none) (xs.map zero) = ((s,some v.1),v.2) := by
  rw [Controller.step,Parity.scan_map]
  simp only [convert,map_map,Option.toList_none,nil_append]
  change ((s, some (Parity.scan (C.signal s) false xs).1),
    (Parity.scan (C.signal s) false xs).2.map id) = _
  rw [map_id]

theorem high (s : σ) (xs : List α) :
    let v := Parity.scan (C.signal s) false xs
    (convert C).step (s,some v.1) v.2 = (((C.step s xs).1,none),(C.step s xs).2.map zero) := by
  let v := Parity.scan (C.signal s) false xs
  let h := Parity.scan (carry (C.signal s)) false v.2
  let g := fun x b => zero (C.edit s x b (Parity.marks (C.signal s) xs%4))
  obtain ⟨ht,he⟩ := split (C.signal s) g false false xs
  change val v.1 h.1 = (0 + Parity.marks (C.signal s) xs)%4 at ht
  rw [Nat.zero_add] at ht
  change ((C.next s (val v.1 h.1),none),
    ((C.push s (val v.1 h.1)).map zero).toList ++
      h.2.map (read (fun x b => zero (C.edit s x b (val v.1 h.1))))) = _
  rw [ht,show h.2.map (read g) = _ from he,Solo.Controller.step]
  simp only [map_append,Option.toList_map]
  unfold Solo.sweep
  have hm (n : ℕ) (ys : List α) : Solo.scanFrom (C.signal s) g n ys =
      (Solo.scanFrom (C.signal s) (fun x b => C.edit s x b (Parity.marks (C.signal s) xs%4)) n ys).map
        zero := by
    induction ys generalizing n with
    | nil => rfl
    | cons x ys ih => rw [Solo.scanFrom,Solo.scanFrom,map_cons,ih]
  rw [hm]; rfl

abbrev Hardware := (convert C).Hardware

variable {C} (D : Hardware C)

def Sends (s : σ) (xs : List α) (t : σ) (ys : List α) :=
  Controller.Sends D (s,none) (xs.map zero) (t,none) (ys.map zero)

def Ends (s : σ) (xs : List α) := Controller.Ends D (s,none) (xs.map zero)

variable {s t u : σ} {xs ys zs : List α}

theorem one (ho : C.stop s = none) (he : C.step s xs = (t,ys)) : Sends D s xs t ys := by
  let v := Parity.scan (C.signal s) false xs
  have h₁ := Controller.one D (s := (s,none)) (by simp [convert,ho]) (low C s xs)
  have h₂ := high C s xs
  rw [he] at h₂
  have h₃ := Controller.one D rfl h₂
  exact Plan.Runs.trans h₁ h₃

theorem done (ho : C.stop s ≠ none) (xs : List α) : Ends D s xs :=
  Controller.end_now D _ (by simp [convert,Option.isSome_iff_ne_none,ho])

variable {D}

theorem Sends.trans (h : Sends D s xs t ys) (g : Sends D t ys u zs) : Sends D s xs u zs :=
  Plan.Runs.trans h g

end UTMs.Binary13.Modulo

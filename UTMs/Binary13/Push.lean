module

public import UTMs.Binary13.Timer

/-!
# Reusing the clock

A push consumes an entire revolution of the timer. No length or
counter derived from the physical layout enters the finite alphabet.
-/

@[expose] public section

namespace UTMs.Binary13.Controller

open List Binary14 Grill13

def ticks (n : ℕ) := replicate n false ++ [true]

@[simp] theorem ticks_length (n : ℕ) : (ticks n).length = n+1 := by simp [ticks]

theorem ticks_succ (n : ℕ) : ticks (n+1) = false :: ticks n := by
  rw [ticks,replicate_succ]; rfl

theorem ticks_shift (n : ℕ) : ticks (n+1) = replicate n false ++ [false,true] := by
  rw [ticks,replicate_succ',append_assoc]; rfl

variable {σ α : Type} {C : Controller σ α} (D : C.Hardware)

theorem allocate (s : σ) (x : α) (xs : List α) (d n k : ℕ) (u : List Bool)
    (hr : n+k = D.r) (hd : n+1+u.length = 2^d) :
    Plan.Runs D (.count s x) (replicate k false) (data xs (encode d (ticks n ++ u)))
      (.wait s) [] (data (x::xs) (encode d (u ++ ticks n))) := by
  induction n generalizing k u with
  | zero =>
    have hk : k = D.r := by omega
    subst k
    exact last D (scan_encode d true u (by omega)) s x xs
  | succ n ih =>
    have hs := scan_encode d false (ticks n ++ u) (by rw [length_append,ticks_length]; omega)
    have h := add_one D hs s x (replicate k false) xs
    rw [append_assoc] at h
    have hg := ih (k+1) (u ++ [false]) (by omega) (by simp; omega)
    rw [replicate_succ (n := k),append_assoc u [false]] at hg
    rw [ticks_succ,cons_append]
    exact h.trans hg

theorem pause (s : σ) (xs : List α) (d n : ℕ) (u : List Bool)
    (hd : n+1+u.length = 2^d) :
    Plan.Runs D (.wait s) [] (data xs (encode d (ticks n ++ u)))
      (.run s) [] (data xs (encode d (u ++ ticks n))) := by
  induction n generalizing u with
  | zero => exact wait_clock D (scan_encode d true u (by omega)) s xs
  | succ n ih =>
    have hs := scan_encode d false (ticks n ++ u) (by rw [length_append,ticks_length]; omega)
    have h := wait_clock D hs s xs
    rw [append_assoc] at h
    have hg := ih (u ++ [false]) (by simp; omega)
    rw [append_assoc u [false]] at hg
    rw [ticks_succ,cons_append]
    exact h.trans hg

def depth (r : ℕ) := Nat.clog 2 (r+2)
def delay (r : ℕ) := 2^depth r-(r+2)

def clock (r : ℕ) := encode (depth r) (ticks r ++ ticks (delay r))

theorem time_eq (r : ℕ) : r+1+(delay r+1) = 2^depth r := by
  have hh : r+2 ≤ 2^depth r := Nat.le_pow_clog (by decide) _
  unfold delay; omega

theorem insert (s : σ) (x : α) (xs : List α) :
    Plan.Runs D (.count s x) [] (data xs (clock D.r))
      (.run s) [] (data (x::xs) (clock D.r)) := by
  have hh := time_eq D.r
  exact (allocate D s x xs (depth D.r) D.r 0 (ticks (delay D.r)) rfl (by rw [ticks_length,hh])).trans
    (pause D s _ _ (delay D.r) (ticks D.r) (by rw [ticks_length]; omega))

def Sends (s : σ) (xs : List α) (t : σ) (ys : List α) :=
  Plan.Runs D (.run s) [] (data xs (clock D.r)) (.run t) [] (data ys (clock D.r))

def Ends (s : σ) (xs : List α) :=
  Plan.Ends D (.run s) [] (data xs (clock D.r))

theorem one {s t : σ} {xs ys : List α} (ho : C.stop s = false)
    (he : C.step s xs = (t,ys)) : Sends D s xs t ys := by
  have ha := run_data C D s xs (clock D.r) ho
  dsimp only [step] at he
  cases he
  dsimp only [advance] at ha
  cases hp : C.push s (Parity.scan (C.signal s) false xs).1 with
  | none => rw [hp] at ha; exact ha
  | some x =>
    rw [hp] at ha
    exact Plan.Runs.trans ha (insert D _ x _)

theorem end_now {s : σ} (xs : List α) (ho : C.stop s = true) : Ends D s xs :=
  Plan.stop D (by simp [plan,order,ho]) [] _

end UTMs.Binary13.Controller

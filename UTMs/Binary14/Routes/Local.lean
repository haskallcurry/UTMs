module

public import UTMs.Binary14.Routes.Machine
public import UTMs.Binary14.Compact.Padding

/-!
# Local paths for F and C

A common transition system contracts each return to L into one step.
At that boundary a return can cost two, four, six or eight moves.
A right turn at C can expose a blank just beyond the represented tape.
The proofs keep that blank, with no bound on the initial tape.
-/

@[expose] public section

namespace UTMs.Binary14.Route

open List State Watch
open Compact.Padding (More extra)

def guarded (x : Config) : Prop :=
  (x.state = F → x.tape.left.headD false = true) ∧
  (x.state = C → x.tape.read = false ∧ x.tape.left.head? = some false)

/-- F reads a bit immediately to the right of a one. After the return,
the head is in L just to the left of that one. Only F on 00 can halt. -/
def core (x : Config) : Option Config :=
  if x.state = F then
    if x.tape.read || x.tape.right.headD false then
      some (back L x.tape.left.tail (true :: false :: x.tape.right))
    else some (fwd C (false :: x.tape.left) x.tape.right)
  else step x

/-- At the final halt some tables leave an additional one next to the head. -/
def image (p : Route) (x : Config) : Config :=
  if x.state = C then ⟨C,p.mark :: x.tape.left.tail,x.tape.read,x.tape.right⟩ else x

def onOne : Route → ℕ
  | .rl .viaC => 4
  | _ => 2

def onPair (p : Route) (next : Bool) : ℕ :=
  match p with
  | .ll _ | .lf _ => 4
  | .lm _ | .rl _ => 6
  | .rm _ => if next then 6 else 8

def cost (p : Route) (x : Config) : ℕ :=
  if x.state = F then
    if x.tape.read then p.onOne
    else if x.tape.right.headD false then p.onPair (x.tape.right.tail.headD false)
    else 1
  else 1

theorem positive (p : Route) (x : Config) : 0 < p.cost x := by
  unfold cost
  split_ifs <;> try decide
  · cases p <;> rename_i a <;> cases a <;> decide
  · cases p <;> simp [onPair]
    split <;> decide

theorem more_self (x : Config) : More x x := by
  exact ⟨0, by simp [extra]⟩

/-- D0 is counted on entry. None of the internal steps of a return
passes through D. -/
def Goes (p : Route) (x u : Config) : Prop :=
  core x = some u ∧ guarded u ∧
    ∃ z, More (p.image u) z ∧ ∀ i : ℕ,
      runFor (logged p.tm.step) (p.cost x) (p.image x,i) =
        some (z, if Event x then i+1 else i)

theorem back_guard (l r : List Bool) : guarded (back L l r) :=
  ⟨(fun h => nomatch h), fun h => nomatch h⟩

theorem one (p : Route) (l r : List Bool) :
    p.Goes ⟨F,true::l,true,r⟩ (back L l (true::false::r)) := by
  refine ⟨rfl,back_guard _ _,_,more_self _,?_⟩
  intro i
  cases p <;> rename_i a <;> cases a <;> rfl

theorem empty (p : Route) (l r : List Bool) (h : r.headD false = false) :
    p.Goes ⟨F,true::l,false,r⟩ (fwd C (false::true::l) r) := by
  cases r with
  | nil => exact ⟨rfl,⟨(fun h => nomatch h),fun _ => ⟨rfl,rfl⟩⟩,_,more_self _,fun _ => rfl⟩
  | cons a r =>
    cases a
    · exact ⟨rfl,⟨(fun h => nomatch h),fun _ => ⟨rfl,rfl⟩⟩,_,more_self _,fun _ => rfl⟩
    · cases h

theorem pair (p : Route) (l r : List Bool) :
    p.Goes ⟨F,true::l,false,true::r⟩ (back L l (true::false::true::r)) := by
  refine ⟨rfl,back_guard _ _,?_⟩
  cases r with
  | nil =>
    cases p <;> rename_i a <;> cases a
    all_goals first
      | exact ⟨_,more_self _,fun _ => rfl⟩
      | exact ⟨_,⟨1,rfl⟩,fun _ => rfl⟩
  | cons b r =>
    refine ⟨_,more_self _,?_⟩
    intro i
    cases p <;> rename_i a <;> cases a <;> cases b <;> rfl

theorem dispatch (p : Route) (x : Config) (h : guarded x) :
    (core x = none ∧ p.tm.step (p.image x) = none ∧ x.state = C) ∨ ∃ u, p.Goes x u := by
  rcases x with ⟨q,l,b,r⟩
  cases q
  case C =>
    have hb : b = false := (h.2 rfl).1
    subst b
    exact .inl ⟨rfl,rfl,rfl⟩
  case F =>
    have hl : l.headD false = true := h.1 rfl
    cases l with
    | nil => cases hl
    | cons a l =>
      change a = true at hl
      subst a
      right
      cases b with
      | true => exact ⟨_,one _ _ _⟩
      | false =>
        cases r with
        | nil => exact ⟨_,empty _ _ [] rfl⟩
        | cons b r =>
          cases b with
          | false => exact ⟨_,empty _ _ (false::r) rfl⟩
          | true => exact ⟨_,pair _ _ _⟩
  all_goals
    cases b <;> refine .inr ⟨_,rfl,⟨?_,?_⟩,_,more_self _,fun _ => rfl⟩
    all_goals first | exact fun _ => rfl | exact fun h => nomatch h

end UTMs.Binary14.Route

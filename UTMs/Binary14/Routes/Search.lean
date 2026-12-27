module

public import UTMs.Binary14.Routes.Machine

/-!
# Finite search for short local returns

There are two possible writes for F0 moving right to C. Allow every
defined action for F1 and C1. A concrete test checks for a return to
L on the prescribed tape within eight steps. The other 25 entries
stay fixed throughout.
-/

@[expose] public section

namespace UTMs.Binary14.Route.Search

open State List

abbrev Action := Binary.Action State
abbrev Choice := Bool × Action × Action

def actions : List Action :=
  [false,true].flatMap fun w => [Dir.left, Dir.right].flatMap fun d =>
    machine.states.map fun q => ⟨w,d,q⟩

def choices : List Choice :=
  [false,true].flatMap fun z => actions.flatMap fun f => actions.map fun c => (z,f,c)

theorem space : choices.length = 6272 := by decide +kernel

theorem covers (v : Choice) : v ∈ choices := by
  rcases v with ⟨z,f,c⟩
  have ha (a : Action) : a ∈ actions := by
    rcases a with ⟨w,d,q⟩
    exact mem_flatMap.mpr ⟨w,by cases w <;> decide,mem_flatMap.mpr
      ⟨d,by cases d <;> decide,mem_map.mpr ⟨q,machine.covers _,rfl⟩⟩⟩
  exact mem_flatMap.mpr ⟨z,by cases z <;> decide,mem_flatMap.mpr
    ⟨f,ha _,mem_map.mpr ⟨c,ha _,rfl⟩⟩⟩

def within (T : Binary.Machine State) (y : Config) : ℕ → Config → Bool
  | 0, _ => false
  | n+1, x => match T.step x with
    | none => false
    | some a => (a == y) || within T y n a

theorem within_iff (T : Binary.Machine State) (y : Config) (n : ℕ) (x : Config) :
    within T y n x ↔ ∃ k, 0 < k ∧ k ≤ n ∧ runFor T.step k x = some y := by
  induction n generalizing x with
  | zero =>
    simp only [within,Bool.false_eq_true,false_iff]
    rintro ⟨k,hk,h,_⟩
    omega
  | succ n ih =>
    rw [within]
    cases hx : T.step x with
    | none =>
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨_ | k,hk,_,hr⟩
      · omega
      · rw [runFor,hx] at hr; cases hr
    | some a =>
      simp only [Bool.or_eq_true,beq_iff_eq,ih]
      constructor
      · rintro (rfl | ⟨k,hk,h,hr⟩)
        · exact ⟨1,by omega,by omega,by rw [runFor,hx]; rfl⟩
        · exact ⟨k+1,by omega,by omega,by rw [runFor,hx,Option.bind_some,hr]⟩
      · rintro ⟨_ | k,hk,h,hr⟩
        · omega
        · rw [runFor,hx,Option.bind_some] at hr
          cases k with
          | zero => cases hr; exact .inl rfl
          | succ k => exact .inr ⟨k+1,by omega,by omega,hr⟩

def trial (T : Binary.Machine State) (b : Bool) (r : List Bool) :=
  within T (back L [false] (true :: false :: r)) 8 ⟨F,[true,false],b,r⟩

def accepts (v : Choice) :=
  let T := patch v.1 v.2.1 v.2.2
  trial T true [false] && trial T false [true,false] && trial T false [true,true]

def catalog : List Route :=
  [.ll .viaC,.rl .viaC,
   .ll .viaL,.lm false,.rl .viaL,.rm false,
   .ll .viaM,.lm true,.rl .viaM,.rm true,
   .lf false,.lf true]

def choice (p : Route) : Choice := (p.mark,⟨false,.left,p.dest⟩,p.turn)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem enumeration : choices.filter accepts = catalog.map choice := by decide +kernel

theorem classification (v : Choice) : accepts v ↔ ∃ p, choice p = v := by
  have h : v ∈ choices.filter accepts ↔ accepts v := by simp [covers v]
  rw [← h,enumeration,mem_map]
  have hc : ∀ p : Route, p ∈ catalog := by
    intro p
    cases p <;> rename_i r <;> cases r <;> decide
  simp [hc]

end UTMs.Binary14.Route.Search

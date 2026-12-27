module

public import UTMs.Binary14.Motion.Packets

/-!
# An executable packet queue with optional timing statistics

The input list is read from the front. Output packets are accumulated
in reverse and turned around once per pass. The correctness proof
compares with the ordinary list queue after each packet operation.
-/

@[expose] public section

namespace UTMs.Binary14.Poly

open List Motion

structure Queue (α : Type) where
  pos : ℕ
  front : List α
  rear : List α

namespace Queue

variable {α : Type}

def flat (c : Queue α) : Counter.Cfg α := ⟨c.pos,c.front ++ c.rear.reverse⟩

def take (c : Queue α) : Option (α × List α × List α) :=
  match c.front with
  | x :: xs => some (x,xs,c.rear)
  | [] => match c.rear.reverse with
    | [] => none
    | x :: xs => some (x,xs,[])

theorem empty (c : Queue α) (h : c.take = none) : c.flat = ⟨c.pos,[]⟩ := by
  rcases c with ⟨q,_|⟨x,xs⟩,ys⟩
  · simp only [take,flat,nil_append] at h ⊢
    split at h
    · congr
    · cases h
  · cases h

theorem taken (c : Queue α) {x : α} {xs ys : List α} (h : c.take = some (x,xs,ys)) :
    c.flat = ⟨c.pos,x :: (xs ++ ys.reverse)⟩ := by
  rcases c with ⟨q,_|⟨z,zs⟩,us⟩
  · simp only [take,flat,nil_append] at h ⊢
    cases he : us.reverse with
    | nil => rw [he] at h; cases h
    | cons a as => rw [he] at h; cases h; simp
  · cases h; rfl

variable (T : Compact.Rules α)

def put (q : ℕ) (x : α) (xs ys : List α) : Queue α :=
  ⟨Compact.advance q (T.move x),xs,(T.out x q).reverse ++ ys⟩

theorem one (c : Queue α) {x : α} {xs ys : List α} (h : c.take = some (x,xs,ys)) :
    T.tick c.flat = some (put T c.pos x xs ys).flat := by
  rw [taken _ h]
  simp [Compact.Rules.tick,put,flat,append_assoc]

variable (score : α → Stats)

def loop : ℕ → ℕ → Queue α → Stats → Option (ℕ × Stats)
  | 0, i, c, a => if c.take.isSome then none else some (i,a)
  | n+1, i, c, a =>
    match c.take with
    | none => some (i,a)
    | some (x,xs,ys) => loop n (i+1) (put T c.pos x xs ys) (a ++ score x)

/-- If timing is disabled, the accumulator need not be inspected. -/
def Works (P : Compact.Frame T) (timed : Bool) (n i : ℕ) (c : Queue α) (a : Stats) : Option (ℕ × Stats) → Prop
  | none => ∃ u, runFor T.tick (n+1) c.flat = some u
  | some (k,v) => ∃ j ≤ n, ∃ q, k = i+j ∧ runFor T.tick j c.flat = some ⟨q,[]⟩ ∧
      (timed = true → v = a ++ Timing.printed P j c.flat)

theorem works (P : Compact.Frame T) (timed : Bool)
    (hs : timed = true → ∀ x, score x = Stats.ofBits (Compact.physical (P.raw x)))
    (n i : ℕ) (c : Queue α) (a : Stats) : Works T P timed n i c a (loop T score n i c a) := by
  induction n generalizing i c a with
  | zero =>
    rw [loop]
    cases h : c.take with
    | none => exact ⟨0,le_rfl,_,rfl,congrArg some (empty _ h),fun _ => (Stats.app_nil a).symm⟩
    | some z =>
      rcases z with ⟨x,xs,ys⟩
      exact ⟨_,by rw [runFor,one T _ h]; rfl⟩
  | succ n ih =>
    rw [loop]
    cases h : c.take with
    | none => exact ⟨0,Nat.zero_le _,_,rfl,congrArg some (empty _ h),fun _ => (Stats.app_nil a).symm⟩
    | some z =>
      rcases z with ⟨x,xs,ys⟩
      let d := put T c.pos x xs ys
      have hh := ih (i+1) d (a ++ score x)
      dsimp only
      generalize he : loop T score n (i+1) d (a ++ score x) = w at hh ⊢
      cases w with
      | none =>
        obtain ⟨u,hu⟩ := hh
        exact ⟨u,by rw [runFor,one T _ h,Option.bind_some]; exact hu⟩
      | some r =>
        rcases r with ⟨k,v⟩
        obtain ⟨j,hj,q,hk,hr,hv⟩ := hh
        refine ⟨j+1,by omega,q,by omega,?_,?_⟩
        · rw [runFor,one T _ h,Option.bind_some]; exact hr
        · intro ht
          rw [hv ht,Stats.assoc,hs ht,Timing.printed,one T _ h,taken _ h]
          rfl

def Correct (timed : Bool) (n i : ℕ) (c : Queue α) (a : Stats) : Option (ℕ × Stats) → Prop
  | none => ∃ u, runFor T.tick (n+1) c.flat = some u
  | some (k,v) => ∃ j ≤ n, ∃ q, k = i+j ∧ runFor T.tick j c.flat = some ⟨q,[]⟩ ∧
      (timed = true → v = a ++ printed T j c.flat)

theorem loop_ok (timed : Bool)
    (hs : timed = true → ∀ x, score x = Stats.ofBits (Compact.physical (T.raw x)))
    (n i : ℕ) (c : Queue α) (a : Stats) : Correct T timed n i c a (loop T score n i c a) :=
  works T score T.frame timed hs n i c a

end Queue

end UTMs.Binary14.Poly

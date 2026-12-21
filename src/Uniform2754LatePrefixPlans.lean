import Uniform2754LatePrefixModeBudget
import Uniform2754LatePrefixPool
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! An explicit list of physical choices for one date. Place the
inner helper first, then remove it before selecting the outer helper. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
noncomputable section
variable {n : ℕ}

inductive Plan (n : ℕ) where
  | idle
  | direct (fresh : Bool) (lane : Fin n) (visit far : Bool)
  | pair (first second : Bool) (inner outer : Fin n)

def directs (a : Bool) (i : Fin n) : List (Plan n) :=
  [.direct a i true false,.direct a i true true,.direct a i false true,.direct a i false false]

def pairs (P : Bool → Finset (Fin n)) (a c : Bool) :=
  (P a).toList.flatMap fun i => ((P c).erase i).toList.map (Plan.pair a c i)

variable (r : Row) (t : ℕ) (s : State) (m mode : ℕ)


def additions (P : Bool → Finset (Fin n)) (a : Bool) : List (Plan n) :=
  if s.slots r a = 0 then [] else
  (if enabled r t a 9 then (P a).toList.flatMap (directs a) else []) ++
  if m == s.center && enabled r t a 8 then
    [false,true].flatMap fun c =>
      if enabled r t c 8 && restCount r s a c > 0 then pairs P a c else []
  else []

def idleOK := t == r.last || (s.pending && mode == 0) || s.center != 0

def plans (P : Bool → Finset (Fin n)) : List (Plan n) :=
  let rest := if idleOK r t s mode then [Plan.idle] else []
  if t == r.last then rest else rest ++ [false,true].flatMap (additions r t s m P)

def Plan.move (p : Plan n) : Move :=
  let next := m + (mode == 2).toNat
  match p with
  | .idle => idleMove s next (idleCheck r t s m mode)
  | .direct a _ true _ => visitMove s next a
  | .direct a _ false true => leaveMove next a
  | .direct a _ false false => joinMove s next a
  | .pair a c _ _ => pairMove s next a c

def lanePoint (d : Fin n → ℕ) (date distance : ℕ) (i : Fin n) :=
  point r.width date distance (d i == 0)

def Plan.mass (d : Fin n → ℕ) : Plan n → ℚ
  | .idle => 1
  | .direct _ i visit far =>
      (if far then unitRate (lanePoint r d t 1024 i) else unitRate (lanePoint r d t 2049 i)) / 2 *
        (if !visit && far && !(rebate r t s && !s.pending) then 2 else 1)
  | .pair _ _ i j => unitRate (lanePoint r d (t+1) 1024 i) *
      unitRate (lanePoint r d (t+1) 1023 j)

def Plan.cost (d : Fin n → ℕ) (F : Move → ℚ) (p : Plan n) :=
  Plan.mass r t s d p * F (Plan.move r t s m mode p)

theorem sum_plan {A : Type} (P : Finset A) (f : A → ℚ) :
    (P.toList.map f).sum = ∑ i ∈ P, f i := by
  classical
  rw [←List.sum_toFinset _ (nodup_toList P),toList_toFinset]

theorem sum_units {A : Type} (P : Finset A) (f : A → ℕ) :
    ∑ i ∈ P, unitRate (f i) = unitRate (∑ i ∈ P, f i) := by
  simp only [unitRate,div_eq_mul_inv,←sum_mul,Nat.cast_sum]

theorem plan_nn (d : Fin n → ℕ) (F : Move → ℚ) (nn : ∀ v, 0 ≤ F v) (p : Plan n) :
    0 ≤ Plan.cost r t s m mode d F p := by
  apply mul_nonneg _ (nn _)
  cases p <;> simp only [Plan.mass,unitRate] <;> (try split_ifs) <;> positivity

#print axioms plan_nn
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

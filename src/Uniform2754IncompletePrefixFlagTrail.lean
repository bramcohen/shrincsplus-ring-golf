import Uniform2754IncompletePrefixPairFlags
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

abbrev Flags := Finset EdgeFlag

def finishFee (a : Flags) : ℚ := if balanced a then 1 else 0

theorem finishNN (a : Flags) : 0 ≤ finishFee a := by
  unfold finishFee
  split <;> norm_num

def flagTrail (F G : Spot → ℚ) (f : Flags → ℚ) : List Spot → Flags → ℚ
  | [],a => f a
  | z::l,a => F z * flagTrail F G f l a +
      if edgeFlag z ∈ a then 0 else G z * flagTrail F G f l (insert (edgeFlag z) a)

theorem flagTrailNN {F G : Spot → ℚ} {f : Flags → ℚ}
    (hF : ∀ z, 0 ≤ F z) (hG : ∀ z, 0 ≤ G z) (hf : ∀ a, 0 ≤ f a)
    (l : List Spot) (a : Flags) : 0 ≤ flagTrail F G f l a := by
  induction l generalizing a with
  | nil => exact hf _
  | cons z l ih =>
    rw [flagTrail]
    refine add_nonneg (mul_nonneg (hF z) (ih a)) ?_
    split
    · exact le_rfl
    exact mul_nonneg (hG z) (ih _)

def finishSet (f : Flags → ℚ) (a : Flags) (s : Finset Spot) :=
  if Set.InjOn edgeFlag (s : Set Spot) ∧ Disjoint a (s.image edgeFlag)
  then f (a ∪ s.image edgeFlag) else 0

#print axioms flagTrailNN
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

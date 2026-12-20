import Uniform2754IncompletePrefixWeightedArea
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
variable {h : ℕ} {F : ℤ → Spot → ℚ}

theorem weightedSum {m : ℕ} (small : m ≤ minAge k (j.val+1))
    (v : Tilt q (j.val+1) h L) (R : Roots) (r : ℕ) {p x : ℚ}
    (hp : 0 ≤ p) (hx : 0 ≤ x) (hf : ∀ y z, 1 ≤ F y z) :
    ∑ o ∈ outlines j k L q, weightedArea (L:=L) v R r p x F o ≤
      areaScale (L:=L) v R r p x * unitTotal m q L p F := by
  have scale := (areaSigns (L:=L) v R r hp hx).1
  have nn (o : Outline) : 0 ≤ weightedArea (L:=L) v R r p x F o := by
    unfold weightedArea
    exact mul_nonneg scale (mul_nonneg (by positivity)
      (trailNN _ (fun z => zero_le_one.trans (hf o.start z)) _))
  refine ((reducedCover j k L q small).bound (fun o _ => nn o)).trans ?_
  exact unitBound m q L _ scale hp F hf (fun _ => le_rfl)

#print axioms weightedSum
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

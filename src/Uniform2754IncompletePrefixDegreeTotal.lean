import Uniform2754IncompletePrefixDegreeSides
import Uniform2754IncompletePrefixDegreePair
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

def degreeTotal (m q L h c e : ℕ) (b : ℕ → Spot → ℚ) :=
  ∑ y ∈ Icc (0:ℤ) (2048-L), bothDegrees m q L y (siteBound L h c b y) (targetDegree e)

theorem degreeCostNN (L h c e : ℕ) {b : ℕ → Spot → ℚ} (nn : ∀ i z, 0 ≤ b i z)
    (o : Outline) : 0 ≤ degreeCost L h c b o e := by
  unfold degreeCost
  exact mul_nonneg (by positivity)
    (SheetMass.reuseNN (Grouped.ceilingNN _ nn _) (degreeBasisNN c o.pattern.degree e) _ _)

theorem singleNN {w : Outline → ℚ} (nn : ∀ o, 0 ≤ w o) (o : Outline) : 0 ≤ singleUse w o := by
  unfold singleUse
  split
  · exact nn _
  exact le_rfl

theorem degreeSum (m q L h c e : ℕ) {b : ℕ → Spot → ℚ} (nn : ∀ i z, 0 ≤ b i z) :
    ∑ o ∈ reduced m q L, singleUse (fun o => degreeCost L h c b o e) o ≤
      degreeTotal m q L h c e b := by
  have pos := singleNN (degreeCostNN L h c e nn)
  refine (pricedBound m q L _ pos).trans (sum_le_sum fun y _ => ?_)
  have hb (z) : 0 ≤ siteBound L h c b y z := Grouped.ceilingNN _ nn _ _
  refine degreeSides m q L y _ hb _ (targetNN e) _ ?_ (degreePair m q L h c e nn y)
  intro ab
  refine sum_nonneg fun s _ => ?_
  unfold activePrice
  split
  · exact pos _
  exact le_rfl

#print axioms degreeSum
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

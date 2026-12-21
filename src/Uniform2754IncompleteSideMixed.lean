import Uniform2754IncompleteSidePair
import Uniform2754IncompleteSideKernels
import Uniform2754IncompleteStartChoice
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
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward

theorem flagsCovered {q L : ℕ} {y : ℤ} {F G : Spot → ℚ} {v : ℚ}
    (hy : y ∈ Icc (0:ℤ) (2048-L)) (hF : ∀ z, 0 ≤ F z) (hG : ∀ z, 0 ≤ G z)
    (price : PairPrice L y (flagStep F G) finishFee ∅ v) :
    bothFlags q L y F G finishFee ≤ v := by
  unfold bothFlags rightFlags
  rw [scanFlags,scanFlags]
  exact pairScan _ _ _ _ _ _ price hy (flagOrder hF hG) (q+2)

theorem degreesCovered {m q L e : ℕ} {y : ℤ} {B : Spot → ℚ} {v : ℚ}
    (hy : y ∈ Icc (0:ℤ) (2048-L)) (hB : ∀ z, 0 ≤ B z)
    (price : PairPrice L y (degreeStep m B) (targetDegree e) 0 v) :
    bothDegrees m q L y B (targetDegree e) ≤ v := by
  unfold bothDegrees rightDegrees
  rw [scanDegrees,scanDegrees]
  exact pairScan _ _ _ _ _ _ price hy (degreeOrder m hB) (q+2)

theorem mixedEntries (m q L h c : ℕ) (P : _root_.Uniform2754.IncompleteRows.Primary)
    {b d : Threshold} (nn : ∀ y i z, 0 ≤ b y i z) (nd : ∀ y i z, 0 ≤ d y i z)
    (flags : ℤ → ℚ) (degrees : ℕ → ℤ → ℚ)
    (fee : ∀ y ∈ Icc (0:ℤ) (2048-L), PairPrice L y (flagStep
      (atLevel m (fun z => (P.p:ℚ) + siteBound L h c (b y) y z))
      (atLevel m (markedFee P.p (siteBound L h c (b y) y)))) finishFee ∅ (flags y))
    (cost : ∀ e ∈ range (q+1-c), ∀ y ∈ Icc (0:ℤ) (2048-L),
      PairPrice L y (degreeStep m (siteBound L h c (d y) y)) (targetDegree e) 0 (degrees e y))
    (fcap : ∑ y ∈ Icc (0:ℤ) (2048-L), flags y ≤ (P.scalar : ℚ))
    (dcap : ∀ e ∈ range (q+1-c), ∑ y ∈ Icc (0:ℤ) (2048-L), degrees e y ≤ (P.degree e : ℚ)) :
    StartChoice m q L h c P := by
  refine ⟨b,nn,Or.inr ⟨?_,d,nd,?_⟩⟩
  · unfold startFlags
    refine le_trans (sum_le_sum fun y hy => ?_) fcap
    have hb (z) : 0 ≤ siteBound L h c (b y) y z := Grouped.ceilingNN _ (nn y) _ _
    exact flagsCovered hy (atLevelNN m fun z => add_nonneg P.p.property (hb z))
      (atLevelNN m (markedNN (show 0 < (P.p:ℚ) from P.positive) hb)) (fee y hy)
  intro e he
  unfold startDegrees
  refine le_trans (sum_le_sum fun y hy => ?_) (dcap e he)
  have hb (z) : 0 ≤ siteBound L h c (d y) y z := Grouped.ceilingNN _ (nd y) _ _
  exact degreesCovered hy hb (cost e he y hy)

#print axioms mixedEntries
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly

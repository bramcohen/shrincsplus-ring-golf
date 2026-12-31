import Alias29HeavySum
import Alias29Product
namespace Short2755.Primary.RootGame.Alias29.Load
open Coverage Credit Shared Grid.Join.CoverageSplit AllRows Gain
open _root_.Short2755.Primary.Grid.Join.Measure
open Windows Distinct Finset RateAudit Census _root_.Alias29 Moment
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
def directFee (p : Block) := p.repair + min p.direct p.first
def linearFee (p : Block) := p.repair + p.first
theorem directNN (p : Block) : 0 ≤ directFee p := by
 refine le_trans ?_ p.best
 exact sum_nonneg fun i _ => mul_nonneg (p.μ.pos i)
  (Moment.nonneg (by decide +kernel : 0 < width) _)
theorem linearNN (p : Block) : 0 ≤ linearFee p := by
 refine le_trans (directNN p) ?_
 exact add_le_add_right (min_le_right ..) _
variable {X K B I : Type} [Fintype X] [DecidableEq X] [Fintype K] [Fintype B] [Fintype I]
namespace Grid
variable (g : Grid B)
def sumFee (φ : Block → ℚ) := ∑ u : Fin 3 × Fin 28 × B,
 commonPrice u.1 u.2.1 * (g.dist u.1 u.2.1).wt u.2.2 * φ (g.cell u.1 u.2.1 u.2.2)
variable (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows)
include h
theorem rescale (φ : Block → ℚ) (nn : ∀ p, 0 ≤ φ p) :
  (∑ u : Fin 3 × Fin 28 × B,
    price w u.1 u.2.1 * (g.dist u.1 u.2.1).wt u.2.2 * φ (g.cell u.1 u.2.1 u.2.2))
   ≤ r * g.sumFee φ := by
 unfold sumFee
 rw [mul_sum]
 apply sum_le_sum
 intro u _
 rw [← mul_assoc r,← mul_assoc r]
 exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
  (ordinary w r h _ _) (Law.pos _ _)) (nn _)
end Grid
theorem bundled (c : Charges) (w : Row) (r : ℚ) (h : (w,r) ∈ AllRows.rows) (hw : w ∈ tightTable)
  (ν : Law K) (m : K → Mask X) (y d : ℚ)
  (hc : c.pooledCost + 2/10^16 ≤ d/10^6)
  (hy : y ≤ ν.ev (Distinct.total (2^40+w.cap) (fun k j => Reweighted.rate (m k).weight (tier j))
    (masked tier (fun k => (m k).allowed) c.f))/2^127 + Cap.F w) :
  y ≤ r*r*d/10^6/2^127 + Cap.F w := by
 have hr := (schedule w r h).1
 refine hy.trans (add_le_add_left (div_le_div_of_nonneg_right
  ((c.total w r h hw ν m).trans ?_) (by positivity)) _)
 rw [mul_div_assoc]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (by nlinarith))
 rw [mul_add]
 exact add_le_add_right (le_mul_of_one_le_left (by norm_num) (by nlinarith)) _
#print axioms bundled
end
end Short2755.Primary.RootGame.Alias29.Load

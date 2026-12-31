import Uniform2752Security2752
import Uniform2752ColumnsCellData
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Ticket Place)
open CellChoice.Build
open KeyTail
open Distinct Reentry Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754P.Interval
open Draw2754P.FundedOffPoint
variable {Dm : Finset ShrincsGolf.Query}
 (Ut : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).top (_root_.Uniform2752.Reuse.Mask.upperHiTop (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
 (Us : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).suffix (_root_.Uniform2752.Reuse.Mask.upperHiSuffix (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
 (Ub : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.UpperRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm).branch (_root_.Uniform2752.Reuse.Mask.upperHiBranch (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm)))
 (Uo : _root_.Alias29.U2754.Images.RawTable → ShrincsGolf.SecretKey → _root_.Uniform2752.Reuse.Mask.OwnerRow (_root_.Uniform2752.Reuse.Mask.layoutDeep Dm))
variable {Msg C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
 (coin : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → Law C)
 (v : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Wide.Scan2754P.Input point2752)
 (adv : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → C → Adv Salt Msg Answer)
 (Q : ℕ) (amount : (_root_.Alias29.U2754.Images.RawTable × Experiment.Seed Dm) → ℝ≥0∞) (actual : ℝ≥0∞)
theorem security_2752_storeUAC
  (ft : ∀ ρ sk t x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ut ρ sk) t x 3)
  (fs : ∀ ρ sk s x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Us ρ sk) s x 2)
  (fb : ∀ ρ sk b x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ub ρ sk) b x 1)
  (fo : ∀ ρ sk p x, _root_.Uniform2752.Reuse.Mask.OwnerFacts (Uo ρ sk) p x)
  (rc : ∀ k i, _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i → _root_.Uniform2754.ChainDetailed.Product.Columns.RootCostV k i)
  (hM1 : 10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375)
  (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
  (colMean : Draw2754P.ratio point2752 * Reentry.tableCost (Columns.meanCol (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD rc)) ≤ 29625/10^6)
  (colFee : Draw2754P.ratio point2752 * Reentry.tableCost (Columns.feeCol (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD rc)) +
    (30980811/151000000000000 : ℚ) ≤ 9625/10^6)
  (colDiag : Draw2754P.ratio point2752 *
    Reentry.tableCost (Uniform2754.ChainDetailed.quoteDiagSV ∅ (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD rc)) ≤ 704628/10^8)
  (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
  (cmp : Comparison point2752
    (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo))
    coin v adv (fun _ _ => 0) Q amount (fun _ => 0))
  (top : actual ≤ ENNReal.ofReal (biasFactor:ℝ) *
    expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
  actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
 security_2752 Ut Us Ub Uo coin v adv Q amount actual ft fs fb fo (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD rc) hM1 hH1
  colMean colFee colDiag low hi cmp top
theorem security_2752_threeLane
  (ft : ∀ ρ sk t x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ut ρ sk) t x 3)
  (fs : ∀ ρ sk s x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Us ρ sk) s x 2)
  (fb : ∀ ρ sk b x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ub ρ sk) b x 1)
  (fo : ∀ ρ sk p x, _root_.Uniform2752.Reuse.Mask.OwnerFacts (Uo ρ sk) p x)
  (tgt : Fin 3 → Fin 28 → ℚ × ℚ × ℚ)
  (hT : ∀ k i, _root_.Uniform2754.ChainDetailed.Product.Columns.chosen k i →
    Reentry.ScalarCell.TBounds k i (tgt k i).1 (tgt k i).2.1 (tgt k i).2.2)
  (hM1 : 10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375)
  (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
  (colMean : Draw2754P.ratio point2752 * Reentry.tableCost (Columns.meanCol (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt hT)) ≤ 29625/10^6)
  (colFee : Draw2754P.ratio point2752 * Reentry.tableCost (Columns.feeCol (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt hT)) +
    (30980811/151000000000000 : ℚ) ≤ 9625/10^6)
  (colDiag : Draw2754P.ratio point2752 *
    Reentry.tableCost (Uniform2754.ChainDetailed.quoteDiagSV ∅ (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt hT)) ≤ 704628/10^8)
  (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
  (cmp : Comparison point2752
    (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm) (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo))
    coin v adv (fun _ _ => 0) Q amount (fun _ => 0))
  (top : actual ≤ ENNReal.ofReal (biasFactor:ℝ) *
    expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu (Experiment.original Dm)) amount) :
  actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) :=
 security_2752 Ut Us Ub Uo coin v adv Q amount actual ft fs fb fo (_root_.Uniform2754.ChainDetailed.Product.Columns.columnsD3 tgt hT) hM1 hH1
  colMean colFee colDiag low hi cmp top
#print axioms security_2752_threeLane
#print axioms security_2752_storeUAC
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

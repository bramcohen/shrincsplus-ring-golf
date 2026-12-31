import Uniform2752FinalPTopPoint36StoreUAV
import Uniform2752MaskFirstFacts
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
namespace Columns
variable (D : ∀ k i, (k,i) ∉ (∅ : Set (Fin 3 × Fin 28)) → Reentry.CellDataV k i)
def meanCol : Reentry.Rates := fun k i => Load.unitCap k * (D k i (Set.notMem_empty _)).meanRoot
def feeCol : Reentry.Rates := fun k i => Load.unitCap k * (D k i (Set.notMem_empty _)).feeRoot
theorem tableCost_add (r s : Reentry.Rates) :
  Reentry.tableCost (fun k i => r k i + s k i) = Reentry.tableCost r + Reentry.tableCost s := by
 simp only [Reentry.tableCost, mul_add, Finset.sum_add_distrib]
theorem qMean_eq : Uniform2754.ChainDetailed.qMeanSV ∅ D = fun k i => repairRate k i + meanCol D k i := by
 funext k i
 simp only [Uniform2754.ChainDetailed.qMeanSV, meanCol, Set.mem_empty_iff_false, dif_neg not_false]
theorem qFee_eq : Uniform2754.ChainDetailed.qFeeSV ∅ D = fun k i => repairRate k i + feeCol D k i := by
 funext k i
 simp only [Uniform2754.ChainDetailed.qFeeSV, feeCol, Set.mem_empty_iff_false, dif_neg not_false]
end Columns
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
theorem security_2752
  (ft : ∀ ρ sk t x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ut ρ sk) t x 3)
  (fs : ∀ ρ sk s x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Us ρ sk) s x 2)
  (fb : ∀ ρ sk b x, _root_.Uniform2752.Reuse.Mask.UpperFacts (Ub ρ sk) b x 1)
  (fo : ∀ ρ sk p x, _root_.Uniform2752.Reuse.Mask.OwnerFacts (Uo ρ sk) p x)
  (D : ∀ k i, (k,i) ∉ (∅ : Set (Fin 3 × Fin 28)) → Reentry.CellDataV k i)
  (hM1 : 10^6 * (5713/4002 : ℚ) * Reentry.tableCost repairRate ≤ 10375)
  (hH1 : 10^6 * largeBill coreHeavy ≤ 71358/100)
  (colMean : Draw2754P.ratio point2752 * Reentry.tableCost (Columns.meanCol D) ≤ 29625/10^6)
  (colFee : Draw2754P.ratio point2752 * Reentry.tableCost (Columns.feeCol D) +
    (30980811/151000000000000 : ℚ) ≤ 9625/10^6)
  (colDiag : Draw2754P.ratio point2752 *
    Reentry.tableCost (Uniform2754.ChainDetailed.quoteDiagSV ∅ D) ≤ 704628/10^8)
  (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
  (cmp : Comparison point2752
    (_root_.Uniform2752.Reuse.Mask.productFail (_root_.Uniform2752.Reuse.Mask.L2752 Dm)
      (_root_.Uniform2752.Reuse.Mask.W2752 Ut Us Ub Uo))
    coin v adv (fun _ _ => 0) Q amount (fun _ => 0))
  (top : actual ≤ ENNReal.ofReal (biasFactor:ℝ) *
    expectedValue (_root_.Uniform2752.Reuse.Mask.avgKeys _root_.Uniform2752.Reuse.Mask.nu
     (Experiment.original Dm)) amount) :
  actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
 have hr2 : Draw2754P.ratio point2752 = 5713/4002 := by
  unfold Draw2754P.ratio; rw [point2752_K]; norm_num
 have hrep : Draw2754P.ratio point2752 * Reentry.tableCost repairRate ≤ 10375/10^6 := by
  rw [hr2]; linarith
 refine witnessed_point2752_36cStoreUAV _ _ coin v adv (fun _ _ => 0) Q amount (fun _ => 0) actual
  ∅ D (a := 20000) (dd := 1150) (by norm_num) le_rfl ?hm ?hr ?hh (704628/10^8) colDiag
  (by norm_num) low cmp hi
  (_root_.Uniform2752.Reuse.Mask.law_of_facts Ut Us Ub Uo ft fs fb fo)
  (fun _ _ => by norm_num) ?loss ?top
 case hm =>
  rw [Columns.qMean_eq, Columns.tableCost_add, mul_add]; linarith
 case hr =>
  rw [Columns.qFee_eq, Columns.tableCost_add, mul_add]; linarith
 case hh =>
  rw [hr2]; linarith
 case loss =>
  rw [expectedValue_const (by simp)]; exact bot_le
 case top =>
  exact top.trans le_add_self
#print axioms security_2752
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P

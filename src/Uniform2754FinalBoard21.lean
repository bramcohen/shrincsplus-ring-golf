import Uniform2754FinalInstalled21
import Uniform2754OrdinaryHistoryProbePickFundedLedger
import Uniform2754OutsideTripleBalance
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Triple.Seam.PhysicalSum
theorem creditDuplicates {ordered credit : ℚ}
    (price : Triple.totalOrdered ≤ ordered/10^6)
    (paid : credit ≤ Triple.rebate) :
    Triple.actualThree ≤ (ordered-credit)/10^6 := by
  unfold Triple.rebate at paid
  linarith only [price,paid]

theorem combinedLedger (C : Costs) (cert : Ledger C) {x y z : ℚ}
    (four : tableCost (posted C 26) ≤ x/10^6)
    (three : Triple.actualThree ≤ y/10^6)
    (other : Triple.totalResidual ≤ z/10^6) :
    (∑ i : Fin 26, retainedAt i) + (∑ j ∈ outsideFour, outsideDelta j) +
      223761/100 ≤ x+y+z+123/1000 := by
  have a := four26 C cert four
  rw [retained_exact,div_le_div_iff_of_pos_right (by norm_num : (0:ℚ) < 10^6)] at a
  have b := Triple.actualSplit.le.trans (add_le_add three other)
  rw [←add_div,le_div_iff₀ (by norm_num : (0:ℚ) < 10^6),outsideSigned] at b
  linarith only [a,b]
#print axioms creditDuplicates
#print axioms combinedLedger
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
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
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer

namespace JointServices
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (Dispatch Family)
namespace KeptNet
variable {K E : Type} [Fintype E] (ξ : K → Law E) (fail : K → Failures)
    (p : K → E → Physical.Basis) (Q : ℕ) (x : K → E → Dispatch Q)
    (a : ∀ k e r H, Fresh.Kept.Execution (p k) (fail k) (x k) e r H)
open _root_.Alias29.Shortage.Keys Experiment ShrincsGolf
open Reentry.Ledger2754.ClosedHigh Contacts
variable (keys : ProbComp K) (actual : ℝ≥0∞)
    {Ω : Type} (trial : K → ProbComp Ω) (win : K → Ω → Prop)
open Reentry.Uniform2754.HighSource Reentry.Uniform2754.HighSource.Return
open Reentry.Uniform2754.HighSource.Return.OrbitReviewed
open Reentry.Ordinary2754

open scoped BigOperators
open _root_.Alias29.U2754.Images (Packet RawTable layouts unpackCoefficients fieldCount installedTransfer install request)
set_option synthInstance.maxSize 35000

open Reentry.Ordinary2754.Triple.Seam.PhysicalSum
theorem fundedBoard21 {D : Finset Query} (lower : K → ProbComp (Seed D)) (g : Seed D → Failures)
    (prior : 𝒮[keys >>= lower] = 𝒮[original D])
    (matchKeys : ∀ k, ∀ t ∈ support (lower k), fail k = g t)
    (trees : Forest g)
    {d1 fourPrice threePrice residualPrice : ℚ}
    (high : largeBill (during deepRate) ≤ d1/10^6)
    (C : Costs) (cert : Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Ledger C)
    (four : Reentry.tableCost (Reentry.Ordinary2754.Triple.Seam.PhysicalSum.posted C 26) ≤ fourPrice/10^6)
    (three : Triple.actualThree ≤ threePrice/10^6)
    (other : Triple.totalResidual ≤ residualPrice/10^6)
    (cap1 : d1 ≤ 2731) (cap2 : fourPrice+threePrice+residualPrice+123/1000 ≤ 4980)
    (pool : d1 + (fourPrice+threePrice+residualPrice+123/1000) ≤ 576518678/10^5)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127)
    (receipts : ∀ k ∈ support keys, usable (fail k) →
      Fresh.Kept.Evidence (ξ k) (p k) (fail k) (x k) (a k) (observedWin trial win k))
    {B : Type} (source : ProbComp B) (image : B → Installation)
    (ideal : expectedValue source (fun b => (image b).ideal) ≤ expectedValue keys (observedWin trial win))
    {A : Type} (realRun : ProbComp A) (success exceptional : A → Prop)
    (game : actual ≤ Pr[success | realRun])
    (bad : Pr[exceptional | realRun] ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ))
    (good : Pr[fun z => success z ∧ ¬ exceptional z | realRun] ≤
      expectedValue source (fun b => (image b).value)) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  exact fundedInstalled21 ξ fail p Q x a keys actual trial win lower g prior matchKeys trees
    high (combinedLedger C cert four three other) cap1 cap2 pool low hi receipts source image ideal
    realRun success exceptional game bad good
#print axioms fundedBoard21
end KeptNet
end JointServices
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754

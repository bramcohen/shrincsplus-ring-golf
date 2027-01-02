import Uniform2754FinalJoin
import Uniform2754ReplayThree
import Uniform2754ReplayLedger
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail Alt131.Bucket

namespace Final2754
open Reentry.Ledger2754 Draw2754
variable {K I J : Type} [Fintype I] [Fintype J]
    (keys : ProbComp K) (fail : K → Failures) (pay : K → ℝ≥0∞) (Q : ℕ) (actual : ℝ≥0∞)
open Reentry Reentry.Ledger2754.ClosedHigh Contacts Batch

structure Inputs (choose : Ordinary2754.Guide) (four rest deep : ℚ) : Prop where
  paired : LastSix
  retained : tableCost (Ordinary2754.keptLayers (Ordinary2754.bucketComputed choose) 26) ≤ four/10^6
  others : tableCost Ordinary2754.otherLayers ≤ rest/10^6
  high : largeBill (during deepRate) ≤ deep/10^6
  ordinaryCap : four+rest+123/1000 ≤ 4980
  deepCap : deep ≤ 2731

variable {guide : Ordinary2754.Guide} {four rest deep : ℚ}
    (inputs : Inputs guide four rest deep)
    (low : 3 ≤ Q) (e : Evidence keys fail pay Q actual I J)
include inputs in
theorem screen : ClosedHigh.Screened (four+rest+123/1000) deep :=
  ⟨through21 inputs.paired,Ordinary2754.retained26 guide inputs.retained inputs.others,inputs.high⟩

include inputs low e in
theorem two_loads (pool : four+rest+123/1000+deep ≤ 4921) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have fit := ClosedHigh.screenedFits (screen inputs) inputs.ordinaryCap inputs.deepCap
  apply assemble keys fail pay Q actual fit _ low e
  unfold Draw2754.gain
  linarith only [pool]

include inputs low e in
theorem three_loads (s : Policy.SizeBundle 19) (v : Policy.rowOK 18)
    (pool : four+rest+123/1000+deep ≤ 5119) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  have fit := replayFits (direct:=1385175886/10^5) (Policy.threeOK s v) Policy.threePrice.1
    (screen inputs) inputs.ordinaryCap inputs.deepCap
  apply assemble keys fail pay Q actual fit _ low e
  linarith only [pool]

#print axioms two_loads
#print axioms three_loads
end Final2754
end
end Short2755.Primary.RootGame.Alias29.External

import Uniform2754FinalWitness
import Uniform2754ReplayFour
import Uniform2754OrdinaryHistoryTimedWhole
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

inductive Route : ℚ → Prop where
  | current : Route 4921
  | next (s : Policy.SizeBundle 19) (v : Policy.rowOK 18) : Route 5119
  | fallback (s16 : Policy.SizeBundle 16) (v16 : Policy.rowOK 15)
      (s19 : Policy.SizeBundle 19) (v19 : Policy.rowOK 18) : Route 5299

theorem Route.funded {bound lo hi : ℚ} (r : Route bound)
    (h : ClosedHigh.Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731)
    (pool : lo+hi ≤ bound) : ∃ room, Fits room ∧ 0 ≤ room+Draw2754.gain := by
  cases r with
  | current =>
    refine ⟨_,ClosedHigh.screenedFits h low high,?_⟩
    unfold Draw2754.gain
    linarith only [pool]
  | next s v =>
    refine ⟨_,replayFits (direct:=1385175886/10^5) (Policy.threeOK s v)
      Policy.threePrice.1 h low high,?_⟩
    linarith only [pool]
  | fallback s v t u =>
    refine ⟨_,replayFits (direct:=1365559566/10^5) (Policy.fourOK s v t u)
      Policy.fourPrice.1 h low high,?_⟩
    linarith only [pool]

theorem funded_execution {bound x y deep : ℚ} (route : Route bound)
    (choose : Ordinary2754.Guide)
    (retained : tableCost (Ordinary2754.keptLayers (Ordinary2754.timedComputed choose) 26) ≤ x/10^6)
    (others : tableCost Ordinary2754.otherLayers ≤ y/10^6)
    (high : largeBill (during deepRate) ≤ deep/10^6)
    (paired : Uniform2754.PairedLow.RaisedChecks)
    (oc : x+y+123/1000 ≤ 4980) (dc : deep ≤ 2731)
    (pool : x+y+123/1000+deep ≤ bound)
    (low : 3 ≤ Q) (e : Witness keys fail pay Q actual I J) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  obtain ⟨_,fit,ok⟩ := route.funded ⟨paired,Ordinary2754.timed26 choose retained others,high⟩ oc dc pool
  exact witnessed keys fail pay Q actual fit ok low e

#print axioms Route.funded
#print axioms funded_execution
end Final2754
end
end Short2755.Primary.RootGame.Alias29.External

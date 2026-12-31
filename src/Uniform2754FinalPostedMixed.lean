import Uniform2754FinalRoutes
import Uniform2754FinalUsable
import Alias29ColumnStopped
import Uniform2754FinalPostedGame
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
open Final2754 Reentry.Ledger2754.ClosedHigh Contacts
variable {Msg K : Type} [Fintype Msg] [DecidableEq Msg]
  (keys : ProbComp K) (fail : K → Failures) (u : K → Input) (adv : K → Adv Salt Msg Answer)
  (Q : ℕ) (n : K → ℕ) (actual : ℝ≥0∞)

def postedPaid (k : K) := postedTotal (u k) (adv k) (Q-2) (n k) (fail k)
local notation "P" => postedPaid fail u adv Q n

theorem postedCombined {room : ℚ} (fit : Fits room) (ok : 0 ≤ room+Draw2754.gain)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k, n k ≤ 2^41)
    (law : Laws keys fail)
    (bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys P + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  apply mixed_horizon keys fail P Q low law _ _ _ actual bridge
  · intro k hk
    rw [postedPaid,postedTotal,dif_pos hk]
    exact postedFixed _ _ _ fit ok (by omega) hi
  · intro k hk h
    rw [postedPaid,postedTotal,dif_neg hk,dif_pos h]
    obtain ⟨w,row,cap,cost⟩ := Wide.Scan2754.postedCharge_bound h (u k) (adv k) (Q-2) (n k) hi
    have b : WeakCase (Q-2) (Wide.Scan2754.postedCharge h (u k) (adv k) (Q-2) (n k)) :=
      ⟨Wide.data h,clean fit ok,w,row,cap,_,Wide.Scan2754.once h (u k).t,n k,hn k,cost⟩
    exact b.bound (by omega)
  · intro k h
    have s : ¬strong (fail k) := by unfold strong; unfold usable at h; omega
    rw [postedPaid,postedTotal,dif_neg s,dif_neg h]
theorem postedFundedGame {bound x y deep : ℚ} (route : Final2754.Route bound)
    (postedChoose : Ordinary2754.Guide)
    (retained : tableCost (Ordinary2754.keptLayers (Ordinary2754.timedComputed postedChoose) 26) ≤ x/10^6)
    (others : tableCost Ordinary2754.otherLayers ≤ y/10^6)
    (high : largeBill (during deepRate) ≤ deep/10^6)
    (paired : Uniform2754.PairedLow.RaisedChecks)
    (oc : x+y+123/1000 ≤ 4980) (dc : deep ≤ 2731)
    (pool : x+y+123/1000+deep ≤ bound)
    (low : 3 ≤ Q) (hi : Q-2 ≤ 2^127) (hn : ∀ k, n k ≤ 2^41)
    (law : Laws keys fail)
    (bridge : actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ) + ENNReal.ofReal (biasFactor:ℝ) *
      (expectedValue keys P + ENNReal.ofReal ((((Q-2:ℕ):ℚ)*perAction):ℝ))) :
    actual ≤ ENNReal.ofReal (((Q:ℚ)*(1/2^127)):ℝ) := by
  obtain ⟨_,fit,ok⟩ := route.funded ⟨paired,Ordinary2754.timed26 postedChoose retained others,high⟩ oc dc pool
  exact postedCombined keys fail u adv Q n actual fit ok low hi hn law bridge
#print axioms postedFundedGame
#print axioms postedCombined
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754

import RootFundRetry
import RetryScanShort
import RetryScanGap
import ShortChanceMany
namespace Short2755.Primary.RootGame.CellChoice.Build
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
open Alt131.Bucket Distinct ShrincsGolfCandidate.CodeW Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv)
open Counter92 (shared sharedCount sharedScan observe goodDigest goodGives Salt)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind detGame detBad)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal

open scoped Classical
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const probEvent_eq_ev_ind ind_of ind_of_not)
variable {K Msg : Type} [DecidableEq Msg] (keys : ProbComp K)
  (F : K → Frozen) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest)

/-! UNTESTED. The good-key retry risk of `retryRisk` at the shorter fuel 2^25: the same expectation bound
1/2^348 holds for at most 2^41 requests, from `RetryBudget.ordinaryFailure25`. The fuel 2^26 definitions are
unchanged. -/

/-- UNTESTED. Retry risk at fuel 2^25. -/
def retryRisk25 (k : K) (n : ℕ) :=
  if KeyPrior.good F k then ENNReal.ofReal ((1-(CountCert.play (F k) unitPay (2^25))^n : ℚ):ℝ)
  else 0

/-- UNTESTED. Expected retry risk at fuel 2^25. -/
theorem retryRiskBound25 (n : ℕ) (h : n ≤ 2^41) :
    expectedValue keys (fun k => retryRisk25 F k n) ≤ ENNReal.ofReal ((1/2^348:ℚ):ℝ) := by
  rw [←ev_const keys (ENNReal.ofReal ((1/2^348:ℚ):ℝ))]
  apply expectedValue_mono_of_support
  intro k _
  unfold retryRisk25
  split
  next ok =>
    have o := (Masks.exactMask (F k) ok.1).mpr ok.2
    have b := AllRows.many _ n (CountCert.play_unit (F k) (2^25)).1
      (RetryBudget.ordinaryFailure25 o) h
    exact ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr (sub_le_comm.mp b))
  next => exact bot_le

/-- UNTESTED. Expected retry risk at fuel 2^25 with the gap route: at most 1/2^354 for at most 2^41 requests,
from `RetryBudget.ordinaryFailureShort` and `RetryBudget.manyShort`. -/
theorem retryRiskShort (n : ℕ) (h : n ≤ 2^41) :
    expectedValue keys (fun k => retryRisk25 F k n) ≤ ENNReal.ofReal ((1/2^354:ℚ):ℝ) := by
  rw [←ev_const keys (ENNReal.ofReal ((1/2^354:ℚ):ℝ))]
  apply expectedValue_mono_of_support
  intro k _
  unfold retryRisk25
  split
  next ok =>
    have o := (Masks.exactMask (F k) ok.1).mpr ok.2
    have b := RetryBudget.manyShort _ n (CountCert.play_unit (F k) (2^25)).1
      (RetryBudget.ordinaryFailureShort o) h
    exact ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr (sub_le_comm.mp b))
  next => exact bot_le

#print axioms retryRiskBound25
#print axioms retryRiskShort
end
end Short2755.Primary.RootGame.CellChoice.Build

import RootFundCompare
import RootFundRetry25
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

/-! UNTESTED. `fundComparison` at the shorter fuel 2^25: the bridge is stated with `totalRisk25` and the risk
input is `riskReal25`; `columnCost` and `RootFundPad.padBound` are used unchanged. -/

variable {K Msg : Type} [DecidableEq Msg] (keys : ProbComp K)
  (F : K → Frozen) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest)

/-- UNTESTED. `fundComparison` at fuel 2^25. -/
theorem fundComparison25 [Fintype Msg] (low : 1 ≤ q) (hi : q ≤ 2^127)
    (n : ℕ) (hn : n ≤ 2^41)
    (key : excluded keys F ≤ ENNReal.ofReal ((1/2^160:ℚ):ℝ))
    (hc : ∀ k, KeyPrior.good F k → expectedValue (oth k) (fun b => ind (b = true)) ≤
      ENNReal.ofReal (Alt131.c:ℝ))
    {v u : ℚ} (hv : 1 ≤ v) (hu : 0 ≤ u)
    (test : PrefixMean.endpoints v u)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (out : outside range13 z ≤ PrefixMean.rest + Net.reclaim u)
    (hp : extendedBill range13 z ≤ PrefixMean.pool + Net.reclaim u)
    (later : extendedBill four z ≤ PrefixMean.late + Net.reclaim u)
    {I : Type} [Fintype I] (α : Law I) (y : I → ℕ) (g : I → ℕ → Fin 5 → ℚ)
    (nn : ∀ i u j, 0 ≤ g i u j)
    (bridge : (α.ev (fun i => rectangle (g i)):ℝ) ≤
      (padded q 0:ℝ) + ((biasFactor*tier:ℚ):ℝ)*(totalRisk25 keys F q oth adv n).toReal) :
    α.ev (fun i => uniform (y i) (g i)) ≤ q*(1/2^127) := by
  have b := riskReal25 keys F q oth adv low hi n hn key hc hv hu test z pos hz hm out hp later
  apply (columnCost α y g nn).trans
  apply le_trans _ (padBound q low)
  apply mul_le_mul_of_nonneg_left _ (by decide +kernel)
  apply (Rat.cast_le (K:=ℝ)).mp
  apply bridge.trans
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left b
    (Rat.cast_nonneg.mpr (by decide +kernel : 0 ≤ biasFactor*tier)))).trans_eq ?_
  rw [←Rat.cast_mul,←Rat.cast_add]
  congr 1
  unfold padded
  ring
#print axioms fundComparison25
end
end Short2755.Primary.RootGame.CellChoice.Build

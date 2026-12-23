import RootFundPriorAt
import RootFundOneAt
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

/-! UNTESTED. `fundPrior` at tape length and scan fuel n+1: the per-key game is `atKeyAt (n+1)` and each good key
is bounded by `fundKeyAt n`; all hypotheses are those of `fundPrior`. n+1 = 2^25 is the shorter service. -/

variable {K Msg : Type} [DecidableEq Msg] (keys : ProbComp K)
  (F : K → Frozen) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest) (n : ℕ)

/-- UNTESTED. `fundPrior` at tape length and scan fuel n+1. -/
theorem fundPriorAt [Fintype Msg] (low : 100 ≤ q) (hi : q ≤ 2^127)
    (hc : ∀ k, KeyPrior.good F k → expectedValue (oth k) (fun b => ind (b = true)) ≤
      ENNReal.ofReal (Alt131.c:ℝ))
    {v u : ℚ} (hv : 1 ≤ v) (hu : 0 ≤ u)
    (test : PrefixMean.endpoints v u)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (out : outside range13 z ≤ PrefixMean.rest + Net.reclaim u)
    (hp : extendedBill range13 z ≤ PrefixMean.pool + Net.reclaim u)
    (later : extendedBill four z ≤ PrefixMean.late + Net.reclaim u) :

    mixedAt keys F q oth adv (n+1) ≤ ENNReal.ofReal (Prefix.ceiling q:ℝ) + excluded keys F := by
  unfold mixedAt excluded
  rw [probEvent_eq_ev_ind,←ev_const keys (ENNReal.ofReal (Prefix.ceiling q:ℝ)),←expectedValue_add]
  apply expectedValue_mono_of_support
  intro k _
  unfold atKeyAt
  by_cases h : KeyPrior.good F k
  · rw [dif_pos h,ind_of_not (not_not.mpr h),add_zero]
    exact fundKeyAt _ (F k) ((Masks.exactMask (F k) h.1).mpr h.2) q (oth k) (adv k) n
      low hi (hc k h) hv hu test z pos hz hm out hp later
  · rw [dif_neg h,ind_of h]
    exact le_add_self
#print axioms fundPriorAt
end
end Short2755.Primary.RootGame.CellChoice.Build

import RootSmallRaw
import RootSmallScale
import RootSmallRun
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

variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
    (a : Bad) (F : Frozen) (o : Ordinary F a)
    (q : ℕ) (oth : ProbComp Bool) (adv : Adv Salt Msg Digest)

local notation "A" => Counter92.oracleAcc F
local notation "D" => goodDigest F o
local notation "R" => Counter92.params (2^26) A D oth

theorem allQueries
    (hc : expectedValue oth (fun b => ind (b = true)) ≤ ENNReal.ofReal (Alt131.c:ℝ))
    {v u : ℚ} (hv : 1 ≤ v) (hu : 0 ≤ u)
    (budget : v*(323/1000)+u ≤ 1) (test : HighTail.Bands.checks v)
    (z : Row → ℚ) (pos : ∀ w ∈ tightTable, 0 ≤ z w)
    (hz : compatible z) (hm : envelope z ≤ 1)
    (out : outside range13 z ≤ PrefixMean.rest + Net.reclaim u)
    (hp : extendedBill range13 z ≤ PrefixMean.pool + Net.reclaim u)
    (later : extendedBill four z ≤ PrefixMean.late + Net.reclaim u) :
    Pr[detBad (Counter92.physical (Counter92.decode F)) | detGame R adv q (2^40)] ≤
      ENNReal.ofReal ((q * (1/2^127) : ℚ):ℝ) := by
  by_cases big : 2^127 ≤ q
  · refine probEvent_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have le : (2:ℚ)^127 ≤ q := by exact_mod_cast big
    have : (1:ℚ) ≤ q*(1/2^127) := by rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]; exact le
    exact_mod_cast this
  by_cases low : 380688 ≤ q
  · exact oneKeyBound a F o q oth adv low (le_of_not_ge big) hc hv hu budget test
      z pos hz hm out hp later
  by_cases p : q = 0
  · subst q
    rw [Counter92.emptyBad]
    exact bot_le
  have hi : q ≤ 380688 := by omega
  have hw : tightG ∈ tightTable := by simp [tightTable]
  have m := (le_add_of_nonneg_right (pos _ hw)).trans (means z hm tightG hw)
  have h := PrefixMean.complete oneKey (fun _ => a) tightG hw m hv test
    ((le_add_of_nonneg_right hu).trans budget) ()
  rw [Counter92.capGame adv q (2^40) R (by omega)]
  refine (Counter92.rawBound F o oth adv q q 8 hc).trans (ENNReal.ofReal_le_ofReal ?_)
  exact (Rat.cast_le (K:=ℝ)).mpr ((Counter92.shortRaw F o oth adv q hi).trans
    (smallScale q (by omega) hi a h))
#print axioms allQueries
end
end Short2755.Primary.RootGame.CellChoice.Build

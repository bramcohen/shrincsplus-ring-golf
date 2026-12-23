import RootFundRetry
import RootFundRetryShort
import RootFundPriorKeyed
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

/-! UNTESTED. The total risk of `riskBound` at the shorter fuel 2^25, with one fuel throughout: the per-key game
`atKeyAt (2^25)` (tape and scans at 2^25, via `fundPriorAt (2^25-1)`) plus the retry risk `retryRisk25`. The bound
is that of `riskBound`, so `RootFundPad.padBound` applies unchanged. -/

variable {K Msg : Type} [DecidableEq Msg] (keys : ProbComp K)
  (F : K → Frozen) (q : ℕ) (oth : K → ProbComp Bool) (adv : K → Adv Salt Msg Digest)

/-- UNTESTED. Total risk at fuel 2^25. -/
def totalRisk25 (n : ℕ) := expectedValue keys (fun k => atKeyAt F q oth adv (2^25) k + retryRisk25 F k n)

/-- UNTESTED. `riskBound` at fuel 2^25. -/
theorem riskBound25 [Fintype Msg] (low : 1 ≤ q) (hi : q ≤ 2^127)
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
    (later : extendedBill four z ≤ PrefixMean.late + Net.reclaim u) :
    totalRisk25 keys F q oth adv n ≤ ENNReal.ofReal ((allowanceAt q+1/2^160+1/2^348 : ℚ):ℝ) := by
  have a0 := allowancePos q
  rw [totalRisk25,expectedValue_add,Rat.cast_add,
    ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr (by positivity))]
  refine add_le_add ?_ (retryRiskBound25 keys F n hn)
  rw [Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr a0) (Rat.cast_nonneg.mpr (by positivity))]
  unfold allowanceAt
  split
  next h =>
    have fp := fundPriorAt keys F q oth adv (2^25-1) h hi hc hv hu test z pos hz hm out hp later
    rw [show 2^25-1+1 = 2^25 by norm_num] at fp
    exact fp.trans (add_le_add le_rfl key)
  next h =>
    refine le_trans ?_ (add_le_add (le_refl _) key)
    unfold excluded
    rw [probEvent_eq_ev_ind,←ev_const keys (ENNReal.ofReal ((q*(99/100/2^127):ℚ):ℝ)),←expectedValue_add]
    apply expectedValue_mono_of_support
    intro k _
    unfold atKeyAt
    by_cases good : KeyPrior.good F k
    · rw [dif_pos good,ind_of_not (not_not.mpr good),add_zero]
      let a := Masks.mask (F k) good.1
      have o : Ordinary (F k) a := (Masks.exactMask (F k) good.1).mpr good.2
      have hw : tightG ∈ tightTable := by simp [tightTable]
      have m := (le_add_of_nonneg_right (pos _ hw)).trans (means z hm tightG hw)
      have b := PrefixMean.completeEndpoints oneKey (fun _ => a) tightG hw m hv hu test ()
      let P := Counter92.params (2^25) (Counter92.oracleAcc (F k)) (goodDigest (F k) o) (oth k)
      change Pr[detBad (Counter92.physical (Counter92.decode (F k))) | detGame P (adv k) q (2^40)] ≤ _
      rw [Counter92.capGame (adv k) q (2^40) P (by omega)]
      refine (Counter92.rawBoundT (F k) o (oth k) (adv k) q q 8 (2^25) (hc k good)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      exact (Rat.cast_le (K:=ℝ)).mpr ((Counter92.shortRawT (F k) o (oth k) (adv k) q (2^25) (by omega)).trans
        (shortPrice q low (by omega) a b))
    · rw [dif_neg good,ind_of good]
      exact le_add_self
/-- UNTESTED. `riskBound` at fuel 2^25 with the retry tail 1/2^354 of `retryRiskShort`. -/
theorem riskBoundShort [Fintype Msg] (low : 1 ≤ q) (hi : q ≤ 2^127)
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
    (later : extendedBill four z ≤ PrefixMean.late + Net.reclaim u) :
    totalRisk25 keys F q oth adv n ≤ ENNReal.ofReal ((allowanceAt q+1/2^160+1/2^354 : ℚ):ℝ) := by
  have a0 := allowancePos q
  rw [totalRisk25,expectedValue_add,Rat.cast_add,
    ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr (by positivity))]
  refine add_le_add ?_ (retryRiskShort keys F n hn)
  rw [Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr a0) (Rat.cast_nonneg.mpr (by positivity))]
  unfold allowanceAt
  split
  next h =>
    have fp := fundPriorAt keys F q oth adv (2^25-1) h hi hc hv hu test z pos hz hm out hp later
    rw [show 2^25-1+1 = 2^25 by norm_num] at fp
    exact fp.trans (add_le_add le_rfl key)
  next h =>
    refine le_trans ?_ (add_le_add (le_refl _) key)
    unfold excluded
    rw [probEvent_eq_ev_ind,←ev_const keys (ENNReal.ofReal ((q*(99/100/2^127):ℚ):ℝ)),←expectedValue_add]
    apply expectedValue_mono_of_support
    intro k _
    unfold atKeyAt
    by_cases good : KeyPrior.good F k
    · rw [dif_pos good,ind_of_not (not_not.mpr good),add_zero]
      let a := Masks.mask (F k) good.1
      have o : Ordinary (F k) a := (Masks.exactMask (F k) good.1).mpr good.2
      have hw : tightG ∈ tightTable := by simp [tightTable]
      have m := (le_add_of_nonneg_right (pos _ hw)).trans (means z hm tightG hw)
      have b := PrefixMean.completeEndpoints oneKey (fun _ => a) tightG hw m hv hu test ()
      let P := Counter92.params (2^25) (Counter92.oracleAcc (F k)) (goodDigest (F k) o) (oth k)
      change Pr[detBad (Counter92.physical (Counter92.decode (F k))) | detGame P (adv k) q (2^40)] ≤ _
      rw [Counter92.capGame (adv k) q (2^40) P (by omega)]
      refine (Counter92.rawBoundT (F k) o (oth k) (adv k) q q 8 (2^25) (hc k good)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      exact (Rat.cast_le (K:=ℝ)).mpr ((Counter92.shortRawT (F k) o (oth k) (adv k) q (2^25) (by omega)).trans
        (shortPrice q low (by omega) a b))
    · rw [dif_neg good,ind_of good]
      exact le_add_self
/-- UNTESTED. Real form of `riskBoundShort`, weakened to the 1/2^348 tail that `RootFundPad.padBound` and the
`fundComparison` step consume. -/
theorem riskReal25 [Fintype Msg] (low : 1 ≤ q) (hi : q ≤ 2^127)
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
    (later : extendedBill four z ≤ PrefixMean.late + Net.reclaim u) :
    (totalRisk25 keys F q oth adv n).toReal ≤ ((allowanceAt q+1/2^160+1/2^348 : ℚ):ℝ) := by
  have a0 := allowancePos q
  have h := riskBoundShort keys F q oth adv low hi n hn key hc hv hu test z pos hz hm out hp later
  have w : ((allowanceAt q+1/2^160+1/2^354 : ℚ):ℝ) ≤ ((allowanceAt q+1/2^160+1/2^348 : ℚ):ℝ) :=
    by
      apply Rat.cast_le.mpr
      have e : (1/2^354 : ℚ) ≤ 1/2^348 := by norm_num
      linarith
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans
    ((ENNReal.toReal_ofReal (Rat.cast_nonneg.mpr (by positivity))).le.trans w)

#print axioms riskBound25
#print axioms riskBoundShort
#print axioms riskReal25
end
end Short2755.Primary.RootGame.CellChoice.Build

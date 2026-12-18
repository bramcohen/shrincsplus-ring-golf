import RootFundPrior
import RetryBatch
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

def retryRisk (k : K) (n : ℕ) :=
  if KeyPrior.good F k then ENNReal.ofReal ((1-(CountCert.play (F k) unitPay (2^26))^n : ℚ):ℝ)
  else 0

theorem retryRiskBound (n : ℕ) (h : n ≤ 2^41) :
    expectedValue keys (fun k => retryRisk F k n) ≤ ENNReal.ofReal ((1/2^348:ℚ):ℝ) := by
  rw [←ev_const keys (ENNReal.ofReal ((1/2^348:ℚ):ℝ))]
  apply expectedValue_mono_of_support
  intro k _
  unfold retryRisk
  split
  next ok =>
    have o := (Masks.exactMask (F k) ok.1).mpr ok.2
    have b := AllRows.many _ n (CountCert.play_unit (F k) (2^26)).1
      (RetryBudget.ordinaryFailure o) h
    exact ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr (sub_le_comm.mp b))
  next => exact bot_le

def totalRisk (n : ℕ) := expectedValue keys (fun k => atKey F q oth adv k + retryRisk F k n)

def allowanceAt (q : ℕ) : ℚ := if 100 ≤ q then Prefix.ceiling q else q*(99/100/2^127)
theorem allowancePos (q : ℕ) : 0 ≤ allowanceAt q := by
  unfold allowanceAt
  split
  next h => exact Prefix.ceilingPos q h
  next => positivity

theorem riskBound [Fintype Msg] (low : 1 ≤ q) (hi : q ≤ 2^127)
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
    totalRisk keys F q oth adv n ≤ ENNReal.ofReal ((allowanceAt q+1/2^160+1/2^348 : ℚ):ℝ) := by
  have a0 := allowancePos q
  rw [totalRisk,expectedValue_add,Rat.cast_add,
    ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr (by positivity))]
  refine add_le_add ?_ (retryRiskBound keys F n hn)
  rw [Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr a0) (Rat.cast_nonneg.mpr (by positivity))]
  unfold allowanceAt
  split
  next h =>
    exact (fundPrior keys F q oth adv h hi hc hv hu test z pos hz hm out hp later).trans
      (add_le_add le_rfl key)
  next h =>
    refine le_trans ?_ (add_le_add (le_refl _) key)
    unfold excluded
    rw [probEvent_eq_ev_ind,←ev_const keys (ENNReal.ofReal ((q*(99/100/2^127):ℚ):ℝ)),←expectedValue_add]
    apply expectedValue_mono_of_support
    intro k _
    unfold atKey
    by_cases good : KeyPrior.good F k
    · rw [dif_pos good,ind_of_not (not_not.mpr good),add_zero]
      let a := Masks.mask (F k) good.1
      have o : Ordinary (F k) a := (Masks.exactMask (F k) good.1).mpr good.2
      have hw : tightG ∈ tightTable := by simp [tightTable]
      have m := (le_add_of_nonneg_right (pos _ hw)).trans (means z hm tightG hw)
      have b := PrefixMean.completeEndpoints oneKey (fun _ => a) tightG hw m hv hu test ()
      let P := Counter92.params (2^26) (Counter92.oracleAcc (F k)) (goodDigest (F k) o) (oth k)
      change Pr[detBad (Counter92.physical (Counter92.decode (F k))) | detGame P (adv k) q (2^40)] ≤ _
      rw [Counter92.capGame (adv k) q (2^40) P (by omega)]
      refine (Counter92.rawBound (F k) o (oth k) (adv k) q q 8 (hc k good)).trans
        (ENNReal.ofReal_le_ofReal ?_)
      exact (Rat.cast_le (K:=ℝ)).mpr ((Counter92.shortRaw (F k) o (oth k) (adv k) q (by omega)).trans
        (shortPrice q low (by omega) a b))
    · rw [dif_neg good,ind_of good]
      exact le_add_self
#print axioms retryRiskBound
#print axioms riskBound
end
end Short2755.Primary.RootGame.CellChoice.Build

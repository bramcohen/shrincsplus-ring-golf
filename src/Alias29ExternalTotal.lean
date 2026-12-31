import Alias29ExternalLedger
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
variable {B : Type} [Fintype B] {g : Load.Grid B} {c : Load.Charges}
    {x : Load.TableLaw g} {y : Load.HighLaw c} {a d : ℚ} (L : Ledger x y a d)
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
variable {K : Type} (keys : ProbComp K) (f : K → Failures) (u : K → Key)
    (adv : K → Adv Salt Msg Answer) (q n : ℕ)
open Refined (reducedTier)
def billAt (k : K) :=
  conditionalPay (u k) (adv k) q n (f k) + extraRetry (u k) n (f k)

include L in
theorem Ledger.mixture (low : 1 ≤ q) (hi : q ≤ 2^127) (hn : n ≤ 2^41)
    (laws : Laws keys f) :
    expectedValue keys (billAt f u adv q n) ≤
      ENNReal.ofReal ((reducedTier*allowanceAt q+1/2^160+1/2^348:ℚ):ℝ) := by
  let score := fun k => conditionalPay (u k) (adv k) q n (f k)
  have bound := Refined.blend keys f laws score _ (allowancePos q)
    (fun k h => by
      unfold score conditionalPay
      rw [dif_pos h]
      exact L.fixed (strongKey (u k) (f k) h) (adv k) q hi)
    (fun k nw w => L.weak (u k) (adv k) q n (f k) nw w low hi hn)
    (fun k bad => by
      have e : ¬strong (f k) := by
        intro h
        unfold usable at bad
        unfold strong at h
        omega
      simp only [score,conditionalPay,dif_neg e,dif_neg bad,le_rfl])
  have z : expectedValue keys (fun k => extraRetry (u k) n (f k)) ≤
      ENNReal.ofReal ((1/2^348:ℚ):ℝ) := by
    rw [←ev_const keys (ENNReal.ofReal ((1/2^348:ℚ):ℝ))]
    apply expectedValue_mono
    intro k
    unfold extraRetry
    split
    next h => exact ENNReal.ofReal_le_ofReal ((Rat.cast_le (K:=ℝ)).mpr (Search.retries _ n hn))
    · exact bot_le
  have nn : 0 ≤ reducedTier := by decide +kernel
  have pa := allowancePos q
  unfold billAt
  rw [expectedValue_add,Rat.cast_add,ENNReal.ofReal_add
    (Rat.cast_nonneg.mpr (by positivity)) (Rat.cast_nonneg.mpr (by positivity))]
  exact add_le_add bound z

open Alt131.Bucket
def extraRoom (q : ℕ) := residualBudget + (tier-reducedTier)*allowanceAt q
def lossCap (q : ℕ) := q * ((223/10^9:ℚ)/2^127)
theorem lossCapFits (q : ℕ) : residualBudget + lossCap q ≤ extraRoom q := by
  have a : (q:ℚ)*(99/100/2^127) ≤ allowanceAt q := by
    unfold allowanceAt;split
    next h => exact (CellChoice.Prefix.ceilingIff q _).mpr (loadShort q h)
    exact le_rfl
  have b : (223/10^9:ℚ)/2^127 ≤ (tier-reducedTier)*(99/100/2^127) := by decide +kernel
  apply add_le_add le_rfl
  refine le_trans (mul_le_mul_of_nonneg_left b (by positivity : (0:ℚ)≤q)) ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left a (by decide +kernel)

theorem lossCombine {K : Type} (keys : ProbComp K) (q : ℕ) (actual bill gap : K → ℝ≥0∞)
    (rest : expectedValue keys (fun k => actual k - (bill k + gap k)) ≤
      ENNReal.ofReal (residualBudget:ℝ))
    (small : expectedValue keys gap ≤ ENNReal.ofReal (lossCap q:ℝ)) :
    expectedValue keys (fun k => actual k - bill k) ≤ ENNReal.ofReal (extraRoom q:ℝ) := by
  refine le_trans (b:=expectedValue keys (fun k => actual k - (bill k+gap k) + gap k)) ?_ ?_
  · apply expectedValue_mono
    intro k
    rw [tsub_le_iff_right,add_assoc,add_comm (gap k) (bill k)]
    exact tsub_le_iff_right.mp le_rfl
  rw [expectedValue_add]
  refine le_trans (add_le_add rest small) ?_
  rw [← ENNReal.ofReal_add (Rat.cast_nonneg.mpr (by decide +kernel : 0 ≤ residualBudget))
    (Rat.cast_nonneg.mpr (by unfold lossCap;positivity)),←Rat.cast_add]
  exact ENNReal.ofReal_le_ofReal (Rat.cast_le.mpr (lossCapFits q))
#print axioms lossCombine
theorem tierPad (q : ℕ) (low : 1 ≤ q) :
    Primary.allowance * (CellChoice.Build.padded q 0 + biasFactor *
      (tier*allowanceAt q + 1/2^160 + 1/2^348 + residualBudget)) ≤ q*(1/2^127) := by
  apply le_trans _ (routePad q low)
  apply mul_le_mul_of_nonneg_left _ (by decide +kernel)
  have h : 1/2^160 + 1/2^348 + residualBudget ≤
      tier*(1/2^160 + 1/2^348 + residualBudget) := by decide +kernel
  have e := mul_le_mul_of_nonneg_left h (by decide +kernel : 0 ≤ biasFactor)
  unfold CellChoice.Build.padded
  linarith only [e]

#print axioms Ledger.mixture
end
end Short2755.Primary.RootGame.Alias29.External

-- rss41004

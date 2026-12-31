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
include L in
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
end
end Short2755.Primary.RootGame.Alias29.External

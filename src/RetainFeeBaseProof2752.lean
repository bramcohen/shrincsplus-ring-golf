import RetainFeeBase2752
import RetainFeeNumeratorProof2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

open Reentry.Partial Reentry.Partial.Flex
open PhysicalSum.ChainRim.Duty.LatePair.Joint
namespace Terminal
open Reentry.Uniform2754.HighSource.Rolling
open RetainPacked2752 (ledgerRow difference iterateDiff)

private theorem ledgerRow_eq (ledger : List (List ℕ)) (j : ℕ) :
    ledgerRow ledger j = Reentry.Uniform2754.HighSource.Rolling.lookup ledger j := by
  induction j generalizing ledger with
  | zero => cases ledger <;> rfl
  | succ j ih =>
    cases ledger with
    | nil => rfl
    | cons _ xs => exact ih xs

private theorem first_eq (xs : List ℤ) :
    RetainPacked2752.first xs = PhysicalSum.ChainRim.read xs 0 := by
  cases xs <;> rfl

private theorem diff_eq (xs : List ℤ) : difference xs = PhysicalSum.ChainRim.delta xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [difference, PhysicalSum.ChainRim.delta, first_eq, ih]

private theorem iter_eq (n : ℕ) (xs : List ℤ) :
    iterateDiff n xs = PhysicalSum.ChainRim.power n xs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterateDiff, PhysicalSum.ChainRim.power, diff_eq, ih]

def sixRows := RimArithmetic.candidate78.take 6

theorem basePrice_eq : RetainPacked2752.basePrice sixRows = bare := by
  rw [sixRows, RetainPacked2752.six_eq]
  funext j i
  simp only [RetainPacked2752.basePrice, first_eq, iter_eq, ledgerRow_eq, bare, PhysicalSum.ChainRim.nums]
  <;> rfl

theorem sixFee_eq (q : ℕ) :
    RetainPacked2752.feeCalc q (RetainPacked2752.basePrice sixRows) (groups q) = tariff q := by
  rw [basePrice_eq, feeCalc_eq]

end Terminal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752

import Uniform2752RetainLateRates
import Uniform2752LocalFourM1

/-! Conditional direct and retain bounds. See docs/reduction/RetainAssembly2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752
open Finset Contacts Cover Batch Paths
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Retain2752 (commonPairRow zRow_le_commonPairRow)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536

def pairTicks : List ℕ :=
  [0, 0, 3, 109, 1578, 12903, 71114,
   291440, 946153, 2498303, 5658299, 11349173, 19927491, 32503332,
   46030442, 58519961, 68676181, 79398964, 84768161, 89528251, 89596323,
   87257178, 75469872, 67723844, 62141866, 47309931, 50051291, 36841554]

def pairCap (t : Fin 28) : ℚ := (pairTicks.getD t.val 0 : ℚ) / 10^6

def PairRows : Prop := ∀ t : Fin 28, 3 ≤ t.val + 1 → zRow t ≤ pairCap t

theorem pairSum : (∑ t, pairCap t) = 1016573717 / 10^6 := by
  decide +kernel

/-- Remaining numerical comparison, only at the 26 charged loads. -/
def CommonPairRows : Prop :=
  ∀ t : Fin 28, 3 ≤ t.val + 1 → commonPairRow t ≤ pairCap t

theorem pairRowsOfCommon (rows : CommonPairRows) : PairRows :=
  fun t lo => (zRow_le_commonPairRow t lo).trans (rows t lo)

theorem directOfPairRows (rows : PairRows) :
    directPrice (2^500) jointTable ≤ 1016573717 / 10^6 := by
  have eq : directPrice (2^500) jointTable = ∑ t, zRow t := by
    unfold directPrice tableCost zRow
    rw [← sum_mul, sum_comm]
  rw [eq]
  refine le_trans (b := ∑ t, pairCap t) (sum_le_sum ?_) ?_
  · intro t _
    by_cases h : t.val+1 ≤ 2
    · simp only [zRow, accountRate, if_pos h, mul_zero, sum_const_zero, zero_mul]
      unfold pairCap
      positivity
    exact rows t (by omega)
  · exact pairSum.le

theorem directOfCommon (rows : CommonPairRows) :
    directPrice (2^500) jointTable ≤ 1016573717 / 10^6 :=
  directOfPairRows (pairRowsOfCommon rows)

theorem retainOfCommonDeckBudget (rows : CommonPairRows) {E : LossDeck}
    (due : Due PhysicalSum.ChainRim.guide E) {T : ℚ}
    (terminal : dutyPrice E ≤ T)
    (budget : 1016573717 / 10^6 + T ≤ 1136) :
    (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000 := by
  have plain : FourDirect PhysicalSum.ChainRim.guide (fun _ => jointTable) :=
    fun j hj i n lo hi d => PhysicalSum.ChainRim.Temperature.fourCheck_joint
      sharedRaw.expand sharedReady j hj i n lo hi d
  have price := (retainedFour plain due).trans
    (combinedPrice (unit := 2^500) (by positivity) jointTable E)
  linarith only [price, directOfCommon rows, terminal, budget]

theorem retainOfCommonBudget (rows : CommonPairRows) {T : ℚ}
    (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ T)
    (budget : 1016573717 / 10^6 + T ≤ 1136) :
    (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000 :=
  retainOfCommonDeckBudget rows (Radius.naturalChecked (R := gridUnit) (by decide))
    terminal budget

theorem retainOfCommon (rows : CommonPairRows)
    (terminal : dutyPrice (Radius.naturalDeck gridUnit) ≤ 117578906 / 10^6) :
    (∑ i : Fin 26, retainedAt i) ≤ 1136 + 123/1000 :=
  retainOfCommonBudget rows terminal (by norm_num)

#print axioms retainOfCommonDeckBudget
#print axioms retainOfCommon

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Joint2752

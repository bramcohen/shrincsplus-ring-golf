import Uniform2754ChainRadiusProofJointShiftLightInvoiceThree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint
set_option exponentiation.threshold 1500000
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)
namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later



def daily (i : Fin 3) (W : Counter) (p : ℕ) : ℚ :=
  Load.commonPrice i 2 * (4 * (Load.unitCap i * priceThree i W p)) * 10^6

theorem perWidthEq (i : Fin 3) (W : Counter) :
    perWidth i W = ∑ p ∈ range 8, daily i W p := by
  unfold perWidth daily
  refine sum_congr rfl fun p _ => ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

def planThree : ℕ → ℕ → ℕ
  | 0,1 => 45019
  | 0,2 => 12963960
  | 0,3 => 28952764
  | 0,4 => 49916161
  | 0,5 => 101286448
  | 0,6 => 138580808
  | 1,1 => 2201
  | 1,2 => 635500
  | 1,3 => 1436542
  | 1,4 => 2563158
  | 1,5 => 5632870
  | 1,6 => 8757822
  | 2,1 => 18
  | 2,2 => 5117
  | 2,3 => 11750
  | 2,4 => 21911
  | 2,5 => 52843
  | 2,6 => 92808
  | _,_ => 0

def DailyProof (i : Fin 3) (W : Counter) :=
  ∀ p : Fin 8, daily i W p ≤ (planThree i.val p:ℚ)/10^9

theorem allPaidThree (G : Fin 3 → Counter) (ok : ∀ i,verifiedCounter i (G i))
    (d : ∀ i, DailyProof i (G i)) : measured 2 ≤ 350957700/10^9 := by
  refine (scalarThree G ok).trans ?_
  refine le_trans (b:=∑ i : Fin 3,∑ p ∈ range 8,(planThree i.val p:ℚ)/10^9) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [perWidthEq]
    exact sum_le_sum fun p hp => d i ⟨p,mem_range.mp hp⟩
  decide +kernel

#print axioms allPaidThree
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

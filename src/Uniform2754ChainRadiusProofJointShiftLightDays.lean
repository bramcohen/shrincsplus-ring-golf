import Uniform2754ChainRadiusProofJointShiftLightReady3
import Uniform2754ChainRadiusProofJointShiftLightSmallUse3to5
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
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
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later


open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid validated)

def priceThree (i : Fin 3) (W : Counter) (p : ℕ) :=
  let u := Event.width i
  if p=7 then
    let z := sumTo (fun l => Nat.choose 3 l * ((u-1)^(3-l) * countRoot u 3 l W)) 4
    (z:ℚ)/(((u^3 * deckUnit gridUnit i 3 0):ℕ):ℚ)
  else if p=0 then (0:ℚ)
  else
    let b : Fin 11 := ⟨7-p,by omega⟩
    let v := prescribed grid u 3 1 1 (b.val-1)
    let z := countStage u 3 b (encodeYoung 3 v) W
    (z:ℚ)/((2^192 * deckUnit gridUnit i 3 b:ℕ):ℚ)

def verifiedCounter (i : Fin 3) (W : Counter) :=
  ∀ d : Fin 4, TableOK 5 (Event.width i) 3
    (fun a _ w => ceilingThree i d a false w) (convert W)

theorem priceThreeLe (i : Fin 3) (W : Counter) (good : verifiedCounter i W) (d : Fin 4) (p : ℕ) :
    finalTicket grid gridUnit i 3 1 1 d p ≤ priceThree i W p := by
  refine (pricedTicketLe applyCeiling _ _ _ _ _ _).trans ?_
  unfold pricedTicket priceThree
  dsimp only
  split
  · rw [sumTo_eq]
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr ?_) (Nat.cast_nonneg _)
    refine sum_le_sum fun l hl => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
    exact (viaRootLe (good d) l (mem_range.mp hl)).trans (countRootLe i l W (mem_range.mp hl))
  split
  · simp [ceilingThree]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr ((viaTableLe (good d) _ _).trans (countStageLe i _ (by dsimp;omega) _ _)))
    (Nat.cast_nonneg _)

def perWidth (i : Fin 3) (W : Counter) :=
  ∑ p ∈ range 8, Load.commonPrice i 2 * (∑ _d : Fin 4,Load.unitCap i * priceThree i W p) * 10^6

theorem scalarThree (G : Fin 3 → Counter) (ok : ∀ i,verifiedCounter i (G i)) :
    measured 2 ≤ ∑ i : Fin 3, perWidth i (G i) := by
  refine (entire grid settings3 2 flight3).trans ?_
  unfold perWidth
  conv_rhs => rw [sum_comm]
  refine sum_le_sum fun p _ => ?_
  unfold subtotal
  rw [if_neg (by decide),sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (by norm_num)
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => ?_)
    (by unfold Load.commonPrice Load.common;positivity)
  have e : settings3 i 2 = (1,1) := by fin_cases i <;> rfl
  rw [e]
  exact mul_le_mul_of_nonneg_left (priceThreeLe i _ (ok i) d p) (Load.capPos i)

#print axioms scalarThree
end Later
end Reuse
end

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

import Uniform2754ChainRadiusProofJointShiftLightTotalMode
import Uniform2754ChainRadiusProofJointShiftLightDoor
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



def lineBill (u b q k : ℕ) (i j : Bool) (M : ℕ → ℕ) (n s : ℕ) (h : Bool) :=
  sumTo (fun e => M (lane q n e) * cachedLine u b k e (n-e) i j s h) (n+1)

theorem lineBillLe (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (n s : ℕ) (h : Bool) (hb : b ≤ 7) (hp : w.k+n ≤ 5) (hs : s ≤ w.k+n) :
    (∑ t : Fin 4, slicedBill 5 u b q w i j M n s h t) ≤ lineBill u b q w.k i j M n s h := by
  have unfoldBill (t : Fin 4) :=
    slicedEq 5 u b q w i j M n s h t (by decide) hb (by omega) hs
  simp only [unfoldBill,if_pos (show n≤5 by omega),bill,lineBill,sumTo_eq]
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  have hz := mem_range.mp he
  rw [←mul_sum]
  apply Nat.mul_le_mul_left
  have z := cacheBound u b w.k e (n-e) i j s h (by omega) (by omega)
  rw [show Paired.lanes e (n-e) = (fun a : Bool => if a then n-e else e) from rfl] at z
  exact z

abbrev CountFee := Bool → ℕ → ℕ
def countState (F : CountFee) : Paired.Duty.Numeric.Kernel := fun h _ w => F h w.k

def lineCost (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : CountFee) (n : ℕ) :=
  if w.k+w.x+n ≤ q then
    (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) *
      sumTo (fun s => lineBill u b q w.k i j M n s true * F true s +
        lineBill u b q w.k i j M n s false * F false s) (w.k+n+1)
  else 0

theorem lineCostLe (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F : CountFee) (n : ℕ) (hb : b ≤ 7) (hq : q ≤ 5) (hm : ∀ r,M r ≤ 2^590) :
    vectorCost 5 u b q w i j M (countState F) n ≤ lineCost u b q w i j M F n := by
  rw [vectorCostEq 5 u b q w i j M (countState F) n (by decide) hb (by omega) hm]
  unfold slicedCost lineCost
  split
  · next h =>
    refine Nat.mul_le_mul_left _ ?_
    rw [sumTo_eq]
    refine sum_le_sum fun s hs => ?_
    rw [mem_range] at hs
    have hp : w.k+n ≤ 5 := by omega
    have hx : s ≤ w.k+n := by omega
    have z (a : Bool) := Nat.mul_le_mul_right (F a s) (lineBillLe u b q w i j M n s a hb hp hx)
    simp only [countState,Paired.Duty.fullStep,Fintype.sum_bool]
    rw [← sum_mul,← sum_mul]
    with_reducible exact Nat.add_le_add (z true) (z false)
  exact le_rfl

#print axioms lineCostLe
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

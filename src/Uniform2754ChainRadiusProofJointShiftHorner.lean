import Uniform2754ChainRadiusProofJointShiftArrShare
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





def ageHorner (A B S : ℕ) (v : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => v 0 0
  | n+1 => S * ageHorner A B S v n + A^n * (v (n+1) 0 * A + v (n+1) 1 * B)

theorem hornerEq (A B S : ℕ) (v : ℕ → ℕ → ℕ) (n : ℕ) :
    ageHorner A B S v n = ∑ z ∈ range (n+1), ∑ t ∈ range (min z 1+1),
      v z t * (A^(z-t) * B^t * S^(n-z)) := by
  induction n with
  | zero => simp [ageHorner]
  | succ n ih =>
    rw [ageHorner,ih,sum_range_succ (n:=n+1)]
    apply congrArg₂ (· + ·)
    · rw [mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [show n+1-z=n-z+1 by have := mem_range.mp hz;omega,pow_succ]
      ac_rfl
    rw [show min (n+1) 1 = 1 by omega,sum_range_succ,sum_range_one]
    simp only [Nat.sub_zero,Nat.add_sub_cancel,Nat.sub_self,pow_zero,pow_one,pow_succ]
    ring

#print axioms hornerEq
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

import Uniform2754ChainRadiusProofJointShiftArrHorner
import Uniform2754ChainRadiusProofJointShiftLight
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
def linearAge (q bits early late : ℕ) :=
  1 + early * 2^bits + late * (2^bits)^(q+1)

theorem slotEq (q bits early late V : ℕ) :
    AgeWords.slot q bits early late V = V * linearAge q bits early late := by
  simp only [AgeWords.slot,linearAge,Nat.shiftLeft_eq,pow_mul]
  ring

theorem foldAgeEq (q bits unit extra V n : ℕ) :
    AgeWords.foldAge q bits unit extra V n =
      ageHorner (linearAge q bits unit unit) (linearAge q bits (2*unit) unit)
        (linearAge q bits extra extra) (AgeWords.sample V) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [AgeWords.foldAge,ageHorner]
    simp only [slotEq,ih,one_mul]
    rw [Nat.mul_comm _ (linearAge q bits extra extra)]

theorem ageNumber (u b q bits V n : ℕ) :
    let x := 2*(den u b/4096)
    AgeWords.foldAge q bits x (num u b) V n =
      ageHorner (gateWord u b (2^bits) q 3 1) (gateWord u b (2^bits) q 3 2)
        (spareWord u b (2^bits) q) (AgeWords.sample V) n := by
  dsimp only
  rw [foldAgeEq]
  simp [gateWord,spareWord,linearAge,rateUnit,Paired.enter,← Nat.mul_assoc]

theorem natRead (bits r P : ℕ) :
    AgeWords.read bits r P = _root_.Alias29.Radix.unpack (2^bits) P r := by
  simp only [AgeWords.read,Nat.shiftRight_eq_div_pow,pow_mul]
  induction r generalizing P with
  | zero => simp [_root_.Alias29.Radix.unpack]
  | succ r ih =>
    rw [_root_.Alias29.Radix.unpack,←ih,Nat.div_div_eq_div_mul,pow_succ']
#print axioms ageNumber
#print axioms natRead
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

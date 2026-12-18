import Uniform2754ChainRadiusProofJointShiftLightLink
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

theorem agePacked (u b q bits V : ℕ) (v : Marked → ℕ) (y : Marked)
    (hy : y ∈ (allMarked q).image young)
    (h : ∀ z ≤ ageLimit q y, ∀ t ≤ min z 1, AgeWords.sample V z t = v (withOld y z t)) :
    AgeWords.packed q bits (2*(den u b/4096)) (num u b) (ageLimit q y)
        y.base.two y.two V = packedInput u b q v y (2^bits) := by
  have ht : y.two ≤ 1 := ((markedYoung q y).mp hy).1.2.2.2.2.2.1
  have e : y.two ≠ 3 := by omega
  have f : y.two ≠ 2 := by omega
  rw [AgeWords.packed, packedInput]
  simp only [ageNumber,slotEq,one_mul]
  have eq : ∀ z ∈ range (ageLimit q y + 1), ∀ t ∈ range (min z 1 + 1),
      AgeWords.sample V z t = v (withOld y z t) :=
    fun z hz t ht => h z (Nat.le_of_lt_succ (mem_range.mp hz)) t (Nat.le_of_lt_succ (mem_range.mp ht))
  have ev (A B S : ℕ) :
      ageHorner A B S (AgeWords.sample V) (ageLimit q y) =
      ageHorner A B S (fun z t => v (withOld y z t)) (ageLimit q y) := by
    rw [hornerEq,hornerEq]
    exact sum_congr rfl fun z hz => sum_congr rfl fun t ht => by rw [eq z hz t ht]
  rw [ev]
  simp only [yellowTerm,Paired.Duty.start,Paired.Duty.erased,Paired.Duty.eraseThree,
    Paired.palette,Paired.Duty.RefinedGate.trim, if_neg e, if_neg f]
  simp [gateWord,linearAge,rateUnit,Paired.enter,e,f,min_comm y.two,← Nat.mul_assoc]
  <;> ac_rfl

theorem agePackedRead (u b q bits V r : ℕ) (v : Marked → ℕ) (y : Marked)
    (hy : y ∈ (allMarked q).image young)
    (h : ∀ z ≤ ageLimit q y, ∀ t ≤ min z 1, AgeWords.sample V z t = v (withOld y z t))
    (hs : packedInput u b q v y 1 < 2^bits) :
    AgeWords.read bits r (AgeWords.packed q bits (2*(den u b/4096)) (num u b)
        (ageLimit q y) y.base.two y.two V) = groupedWord u b q (allMarked q) v y r := by
  rw [natRead,agePacked u b q bits V v y hy h,←packedInputEq _ _ _ _ _ _ hy,ageEq]
  exact groupRead _ _ _ _ _ _ _ _ (by rwa [←ageEq,packedInputEq _ _ _ _ _ _ hy])
#print axioms agePackedRead
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

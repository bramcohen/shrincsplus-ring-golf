import Uniform2754LightFront28

/-! UNTESTED. Each front transition has zero coefficients for the
second coordinate. Neither the early layers nor the two stamp
schedules depend on the packing stride. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

namespace MenuDP.BatchMenu.Scalar.Direct.General

theorem transfer_stride (L q : ℕ) (big : Bool) (f : Weight) :
    transfer L (advanceCost q big f) = transfer 0 (advanceCost q big f) := by
  funext w n B
  cases n with
  | zero => rfl
  | succ n => simp [transfer, advanceCost, cif]

theorem early_stride (L q : ℕ) (big : Bool) :
    earlyPass L q big = earlyPass 0 q big := by
  funext A
  unfold earlyPass
  split
  · exact transfer_stride L q big _
  · rfl

theorem front_stride (μ L q : ℕ) (d : Fin 4) (k : ℕ) (m : Mask) (big : Bool) :
    ShiftWords.front μ L q d k m big = ShiftWords.front μ 0 q d k m big := by
  simp only [ShiftWords.front, ShiftWords.first, ShiftWords.frontLayer,
    early_stride L q big, transfer_stride L q big]

theorem front28_stride (μ L B q : ℕ) (d : Fin 4) (k : ℕ) (m : Mask)
    (big : Bool) (n : ℕ) (hn : n ≤ 28) :
    front28 μ L B q d k m big n = front28 μ 0 B q d k m big n := by
  rw [← front28_shift μ L B q d k m big n hn, front_stride]
  exact front28_shift μ 0 B q d k m big n hn

#print axioms front28_stride
end MenuDP.BatchMenu.Scalar.Direct.General
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow

import Uniform2754ChainWarmProofTraceLagHornerAnyQ9
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws


namespace Forward.RoundedRates.Direct.Inverse.Frames.AnyLoad.Small.L9
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu.Scalar.Direct.General
set_option maxHeartbeats 250000000
set_option maxRecDepth 60000
set_option exponentiation.threshold 100000

open EightMenu (key ordered owner8 owned)
open WarmCore.Intake.Light
theorem passF9 : menu.Front 0 (masked 9) := by
  apply menu.frontFrom
  rw [show (maskSlot (masked 9)).val = 9 by decide +kernel]
  rw [show masked 9 = ({0,3} : Mask) by decide +kernel]
  decide +kernel

theorem passF10 : menu.Front 1 (masked 10) := by
  apply menu.frontFrom
  rw [show (maskSlot (masked 10)).val = 10 by decide +kernel]
  rw [show masked 10 = ({1,3} : Mask) by decide +kernel]
  decide +kernel

theorem passF11 : menu.Front 0 (masked 11) := by
  apply menu.frontFrom
  rw [show (maskSlot (masked 11)).val = 11 by decide +kernel]
  rw [show masked 11 = ({0,1,3} : Mask) by decide +kernel]
  decide +kernel

theorem passF12 : menu.Front 2 (masked 12) := by
  apply menu.frontFrom
  rw [show (maskSlot (masked 12)).val = 12 by decide +kernel]
  rw [show masked 12 = ({2,3} : Mask) by decide +kernel]
  decide +kernel

theorem passF13 : menu.Front 0 (masked 13) := by
  apply menu.frontFrom
  rw [show (maskSlot (masked 13)).val = 13 by decide +kernel]
  rw [show masked 13 = ({0,2,3} : Mask) by decide +kernel]
  decide +kernel

theorem passF14 : menu.Front 1 (masked 14) := by
  apply menu.frontFrom
  rw [show (maskSlot (masked 14)).val = 14 by decide +kernel]
  rw [show masked 14 = ({1,2,3} : Mask) by decide +kernel]
  decide +kernel

theorem passF15 : menu.Front 0 (masked 15) := by
  apply menu.frontFrom
  rw [show (maskSlot (masked 15)).val = 15 by decide +kernel]
  rw [show masked 15 = ({0,1,2,3} : Mask) by decide +kernel]
  decide +kernel

theorem passG0L0 : menu.Back 0 (masked 0) := by
  apply menu.backFrom
  have r : key (masked 0) = 0 := by
    unfold key
    have h : ¬isolated (masked 0) := by unfold PhysicalSum.ChainRim.PackedRow.isolated; decide +kernel
    rw [if_neg h]
    all_goals decide +kernel
  rw [r,show masked 0 = (∅ : Mask) by decide +kernel]
  have hrew : ∀ B, rearValue 9 B 9 0 (∅ : Mask) false = (fun n => lateStart 9 B 9 9 (∅ : Mask) false n) := by
    intro B
    funext n
    simp [rearValue,Wide.History2754.firstLoss]
  have slots : PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots (fun i => i ∈ (∅ : Mask)) = [] := by
    simp [PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  simp only [rearCheck,show menu.q = 9 by rfl,hrew,lateStart,slots]
  decide +kernel

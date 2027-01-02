import Uniform2754ChainWarmProofFour
import Uniform2754ChainWarmProofMenuPack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
open Polynomial _root_.Uniform2754.ChainRimPack
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)
open Wide.History2754.Draws
noncomputable section
set_option exponentiation.threshold 65536
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000
section
namespace FourPool

open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu
namespace Tabulated

def test (l : ℕ) (m : Mask) : Prop :=
  ∀ e : Fin 5,
    let y := BatchMenu.back e.val 4 l m false
    y e.val 1 < BatchMenu.radix e.val ∧
      ∀ s : Fin 3, ∀ j : Fin 5, s.val ≤ e.val → j.val ≤ e.val →
        pull y e.val s.val j.val ≤ upG m.card s.val e.val j.val

theorem covered (l : ℕ) (m : Mask) (ok : test l m) : Rear l m := by
  intro s e j hs hj
  unfold backRow
  rw [if_neg (by omega)]
  rw [backRead 4 l m false e.val s.val j.val hs hj (ok e).1]
  exact (ok e).2 s j hs hj

theorem lifted15At0 : Rear 0 (masked 15) := by
  apply covered
  have z : masked 15 = ({0,1,2,3} : Mask) := by decide +kernel
  rw [z]
  simp [test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
end Tabulated
end FourPool
end

namespace FourPool
theorem rear15At0 : Rear 0 (masked 15) := Tabulated.lifted15At0
theorem rear14At0 : Rear 0 (masked 14) := by
  apply Tabulated.covered
  have z : masked 14 = ({1,2,3} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear14At0
theorem rear13At0 : Rear 0 (masked 13) := by
  apply Tabulated.covered
  have z : masked 13 = ({0,2,3} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear13At0
theorem rear12At0 : Rear 0 (masked 12) := by
  apply Tabulated.covered
  have z : masked 12 = ({2,3} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear12At0
theorem rear11At0 : Rear 0 (masked 11) := by
  apply Tabulated.covered
  have z : masked 11 = ({0,1,3} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear11At0
theorem rear10At0 : Rear 0 (masked 10) := by
  apply Tabulated.covered
  have z : masked 10 = ({1,3} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear10At0
theorem rear9At0 : Rear 0 (masked 9) := by
  apply Tabulated.covered
  have z : masked 9 = ({0,3} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear9At0
theorem rear8At2 : Rear 2 (masked 8) := by
  apply Tabulated.covered
  have z : masked 8 = ({3} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear8At2
theorem rear8At1 : Rear 1 (masked 8) := by
  apply Tabulated.covered
  have z : masked 8 = ({3} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear8At1
theorem rear8At0 : Rear 0 (masked 8) := by
  apply Tabulated.covered
  have z : masked 8 = ({3} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear8At0
theorem rear7At0 : Rear 0 (masked 7) := by
  apply Tabulated.covered
  have z : masked 7 = ({0,1,2} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear7At0
theorem rear6At0 : Rear 0 (masked 6) := by
  apply Tabulated.covered
  have z : masked 6 = ({1,2} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear6At0
theorem rear5At0 : Rear 0 (masked 5) := by
  apply Tabulated.covered
  have z : masked 5 = ({0,2} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear5At0
theorem rear4At1 : Rear 1 (masked 4) := by
  apply Tabulated.covered
  have z : masked 4 = ({2} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear4At1
theorem rear4At0 : Rear 0 (masked 4) := by
  apply Tabulated.covered
  have z : masked 4 = ({2} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear4At0
theorem rear3At0 : Rear 0 (masked 3) := by
  apply Tabulated.covered
  have z : masked 3 = ({0,1} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear3At0
theorem rear2At0 : Rear 0 (masked 2) := by
  apply Tabulated.covered
  have z : masked 2 = ({1} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear2At0
theorem rear1At0 : Rear 0 (masked 1) := by
  apply Tabulated.covered
  have z : masked 1 = ({0} : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
#print axioms rear1At0
theorem rear0At0 : Rear 0 (masked 0) := by
  apply Tabulated.covered
  have z : masked 0 = (∅ : Mask) := by decide +kernel
  rw [z]
  simp [Tabulated.test,BatchMenu.back,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
end FourPool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight

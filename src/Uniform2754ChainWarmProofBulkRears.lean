import Uniform2754ChainWarmProofBulk
import Uniform2754ChainWarmProofBulkG5
import Uniform2754ChainWarmProofBulkG6
import Uniform2754ChainWarmProofBulkG7
import Uniform2754ChainWarmProofBulkG8
import Uniform2754ChainWarmProofBulkG9
import Uniform2754ChainWarmProofBulkG8Live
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
namespace Bulk

theorem rear4At1 : Rear 1 (masked 4) := by
  have h : masked 4 = ({2} : Mask) := by decide +kernel
  rw [h]
  unfold Rear
  simp [backRow,finalRows,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem rear4At0 : Rear 0 (masked 4) := by
  have h : masked 4 = ({2} : Mask) := by decide +kernel
  rw [h]
  unfold Rear
  simp [backRow,finalRows,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem rear3At0 : Rear 0 (masked 3) := by
  have h : masked 3 = ({0,1} : Mask) := by decide +kernel
  rw [h]
  unfold Rear
  simp [backRow,finalRows,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem rear2At0 : Rear 0 (masked 2) := by
  have h : masked 2 = ({1} : Mask) := by decide +kernel
  rw [h]
  unfold Rear
  simp [backRow,finalRows,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem rear15At0 : Rear 0 (masked 15) := by
  have h : masked 15 = ({0,1,2,3} : Mask) := by decide +kernel
  rw [h]
  unfold Rear
  simp [backRow,finalRows,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem rear14At0 : Rear 0 (masked 14) := by
  have h : masked 14 = ({1,2,3} : Mask) := by decide +kernel
  rw [h]
  unfold Rear
  simp [backRow,finalRows,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem rear13At0 : Rear 0 (masked 13) := by
  have h : masked 13 = ({0,2,3} : Mask) := by decide +kernel
  rw [h]
  unfold Rear
  simp [backRow,finalRows,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem rear12At0 : Rear 0 (masked 12) := by
  have h : masked 12 = ({2,3} : Mask) := by decide +kernel
  rw [h]
  unfold Rear
  simp [backRow,finalRows,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem rear11At0 : Rear 0 (masked 11) := by
  have h : masked 11 = ({0,1,3} : Mask) := by decide +kernel
  rw [h]
  unfold Rear
  simp [backRow,finalRows,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem rear10At0 : Rear 0 (masked 10) := by
  have h : masked 10 = ({1,3} : Mask) := by decide +kernel
  rw [h]
  unfold Rear
  simp [backRow,finalRows,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem rear1At0 : Rear 0 (masked 1) := by
  have h : masked 1 = ({0} : Mask) := by decide +kernel
  rw [h]
  unfold Rear
  simp [backRow,finalRows,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem rear0At0 : Rear 0 (masked 0) := by
  have h : masked 0 = (∅ : Mask) := by decide +kernel
  rw [h]
  unfold Rear
  simp [backRow,finalRows,Wide.History2754.firstLoss,PhysicalSum.ChainRim.PackedRow.MenuDP.menuSlots]
  decide +kernel
end Bulk
end

namespace Bulk

theorem rears : ∀ x : Fin 16, Rear 0 (masked x) := by
  intro x
  fin_cases x
  · exact rear0At0
  · exact rear1At0
  · exact rear2At0
  · exact rear3At0
  · exact rear4At0
  · exact rear5At0
  · exact rear6At0
  · exact rear7At0
  · exact rear8At0
  · exact rear9At0
  · exact rear10At0
  · exact rear11At0
  · exact rear12At0
  · exact rear13At0
  · exact rear14At0
  · exact rear15At0

theorem backMenu (w : Mask) (n : ℕ) (hn : n ≤ 1) : Rear (lateClass w n) w := by
  by_cases e : lateClass w n = 0
  · rw [e,←maskSlot_ok w]
    exact rears _
  by_cases h : isolated w
  · rw [lateClass,if_pos h] at e ⊢
    obtain ⟨i,hi,rfl⟩ := h
    rw [show min 11 n = 1 by omega]
    have z : i=2 ∨ i=3 := by omega
    rcases z with rfl|rfl
    · rw [←show masked 4 = ({2} : Mask) by decide +kernel]
      exact rear4At1
    rw [←show masked 8 = ({3} : Mask) by decide +kernel]
    exact rear8At1
  · simp [lateClass,h] at e
end Bulk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight

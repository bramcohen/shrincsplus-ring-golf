import Uniform2754ChainWarmProofBulk
import Uniform2754ChainWarmProofBulkF7
import Uniform2754ChainWarmProofBulkF8
import Uniform2754ChainWarmProofBulkF9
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

theorem front6 : Front 1 (masked 6) := by
  have h : masked 6 = ({1,2} : Mask) := by decide +kernel
  rw [h]
  unfold Front
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem front5 : Front 0 (masked 5) := by
  have h : masked 5 = ({0,2} : Mask) := by decide +kernel
  rw [h]
  unfold Front
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem front4 : Front 2 (masked 4) := by
  have h : masked 4 = ({2} : Mask) := by decide +kernel
  rw [h]
  unfold Front
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem front3 : Front 0 (masked 3) := by
  have h : masked 3 = ({0,1} : Mask) := by decide +kernel
  rw [h]
  unfold Front
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem front2 : Front 1 (masked 2) := by
  have h : masked 2 = ({1} : Mask) := by decide +kernel
  rw [h]
  unfold Front
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem front15 : Front 0 (masked 15) := by
  have h : masked 15 = ({0,1,2,3} : Mask) := by decide +kernel
  rw [h]
  unfold Front
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem front14 : Front 1 (masked 14) := by
  have h : masked 14 = ({1,2,3} : Mask) := by decide +kernel
  rw [h]
  unfold Front
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem front13 : Front 0 (masked 13) := by
  have h : masked 13 = ({0,2,3} : Mask) := by decide +kernel
  rw [h]
  unfold Front
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem front12 : Front 2 (masked 12) := by
  have h : masked 12 = ({2,3} : Mask) := by decide +kernel
  rw [h]
  unfold Front
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem front11 : Front 0 (masked 11) := by
  have h : masked 11 = ({0,1,3} : Mask) := by decide +kernel
  rw [h]
  unfold Front
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem front10 : Front 1 (masked 10) := by
  have h : masked 10 = ({1,3} : Mask) := by decide +kernel
  rw [h]
  unfold Front
  decide +kernel
end Bulk
end

section
namespace Bulk

theorem front1 : Front 0 (masked 1) := by
  have h : masked 1 = ({0} : Mask) := by decide +kernel
  rw [h]
  unfold Front
  decide +kernel
end Bulk
end

namespace Bulk

def owner (x : Fin 16) : Fin 4 :=
  if x.val.testBit 0 then 0 else if x.val.testBit 1 then 1 else if x.val.testBit 2 then 2 else 3

theorem ordering : ∀ (x : Fin 16) (d : Fin 4), masked x ∈ Bands.first d → x ≠ 0 ∧ owner x = d := by
  decide +kernel

theorem fronts : ∀ x : Fin 16, x ≠ 0 → Front (owner x) (masked x) := by
  intro x
  fin_cases x
  · exact fun e => (e rfl).elim
  · exact fun _ => front1
  · exact fun _ => front2
  · exact fun _ => front3
  · exact fun _ => front4
  · exact fun _ => front5
  · exact fun _ => front6
  · exact fun _ => front7
  · exact fun _ => front8
  · exact fun _ => front9
  · exact fun _ => front10
  · exact fun _ => front11
  · exact fun _ => front12
  · exact fun _ => front13
  · exact fun _ => front14
  · exact fun _ => front15

theorem frontMenu (d : Fin 4) (m : Mask) (h : m ∈ Bands.first d) : Front d m := by
  rw [←maskSlot_ok m] at h ⊢
  obtain ⟨e, rfl⟩ := ordering (maskSlot m) d h
  exact fronts _ e
end Bulk
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight

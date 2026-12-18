import Uniform2754ChainWarmProofBulkG0
import Uniform2754ChainWarmProofBulkG1
import Uniform2754ChainWarmProofBulkG2
import Uniform2754ChainWarmProofBulkG3
import Uniform2754ChainWarmProofBulkG4
import Uniform2754ChainWarmProofBulkG5
import Uniform2754ChainWarmProofBulkG6
import Uniform2754ChainWarmProofBulkG7
import Uniform2754ChainWarmProofBulkG8
import Uniform2754ChainWarmProofBulkG9
import Uniform2754ChainWarmProofBulkG10
import Uniform2754ChainWarmProofBulkG11
import Uniform2754ChainWarmProofBulkG12
import Uniform2754ChainWarmProofBulkG13
import Uniform2754ChainWarmProofBulkG14
import Uniform2754ChainWarmProofBulkG15
import Uniform2754ChainWarmProofBulkG4Live
import Uniform2754ChainWarmProofBulkG8Live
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

#print axioms backMenu


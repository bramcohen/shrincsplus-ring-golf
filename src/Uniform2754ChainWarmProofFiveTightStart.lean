import Uniform2754ChainWarmProofFiveTightCore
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

namespace FiveTightPool
def thin (d : Fin 4) (l : ℕ) :=
  ∑ m ∈ Bands.first d, banded (5-l) (min (5-l) 2) fun n =>
    if 3 < l+n then 0 else ∑ v ∈ range (l+n+1),
      peak n (fun t => A3 16 7 m l n t v false + A3 16 7 m l n t v true) *
        max 0 (panel (l+n) v m.card)

theorem thinEq (d : Fin 4) (l : ℕ) : startQ5 d l = thin d l := by
  unfold startQ5 thin
  apply sum_congr rfl
  intro m _
  apply congrArg (banded _ _)
  funext n
  split
  · rename_i hn
    have z : ∀ v f,panel (l+n) v f = 0 := by
      intro v f
      unfold panel
      split <;> first | rfl | omega
    simp [z]
  rfl

theorem thinAt0L0 : max 0 (thin 0 0) ≤ cutoffQ5 0 0 0 := by decide +kernel
theorem thinAt0L1 : max 0 (thin 0 1) ≤ cutoffQ5 0 0 1 := by decide +kernel
theorem thinAt0L2 : max 0 (thin 0 2) ≤ cutoffQ5 0 0 2 := by decide +kernel
theorem thinAt0L3 : max 0 (thin 0 3) ≤ cutoffQ5 0 0 3 := by decide +kernel
theorem thinAt0L4 : max 0 (thin 0 4) ≤ cutoffQ5 0 0 4 := by decide +kernel
theorem thinAt0L5 : max 0 (thin 0 5) ≤ cutoffQ5 0 0 5 := by decide +kernel
theorem thinAt0 (l : Fin 6) : max 0 (thin 0 l.val) ≤ cutoffQ5 0 0 l.val := by
  fin_cases l
  · exact thinAt0L0
  · exact thinAt0L1
  · exact thinAt0L2
  · exact thinAt0L3
  · exact thinAt0L4
  · exact thinAt0L5
theorem thinAt1L0 : max 0 (thin 1 0) ≤ cutoffQ5 0 0 0 := by decide +kernel
theorem thinAt1L1 : max 0 (thin 1 1) ≤ cutoffQ5 0 0 1 := by decide +kernel
theorem thinAt1L2 : max 0 (thin 1 2) ≤ cutoffQ5 0 0 2 := by decide +kernel
theorem thinAt1L3 : max 0 (thin 1 3) ≤ cutoffQ5 0 0 3 := by decide +kernel
theorem thinAt1L4 : max 0 (thin 1 4) ≤ cutoffQ5 0 0 4 := by decide +kernel
theorem thinAt1L5 : max 0 (thin 1 5) ≤ cutoffQ5 0 0 5 := by decide +kernel
theorem thinAt1 (l : Fin 6) : max 0 (thin 1 l.val) ≤ cutoffQ5 0 0 l.val := by
  fin_cases l
  · exact thinAt1L0
  · exact thinAt1L1
  · exact thinAt1L2
  · exact thinAt1L3
  · exact thinAt1L4
  · exact thinAt1L5
theorem thinAt2L0 : max 0 (thin 2 0) ≤ cutoffQ5 0 0 0 := by decide +kernel
theorem thinAt2L1 : max 0 (thin 2 1) ≤ cutoffQ5 0 0 1 := by decide +kernel
theorem thinAt2L2 : max 0 (thin 2 2) ≤ cutoffQ5 0 0 2 := by decide +kernel
theorem thinAt2L3 : max 0 (thin 2 3) ≤ cutoffQ5 0 0 3 := by decide +kernel
theorem thinAt2L4 : max 0 (thin 2 4) ≤ cutoffQ5 0 0 4 := by decide +kernel
theorem thinAt2L5 : max 0 (thin 2 5) ≤ cutoffQ5 0 0 5 := by decide +kernel
theorem thinAt2 (l : Fin 6) : max 0 (thin 2 l.val) ≤ cutoffQ5 0 0 l.val := by
  fin_cases l
  · exact thinAt2L0
  · exact thinAt2L1
  · exact thinAt2L2
  · exact thinAt2L3
  · exact thinAt2L4
  · exact thinAt2L5
theorem thinAt3L0 : max 0 (thin 3 0) ≤ cutoffQ5 0 0 0 := by decide +kernel
theorem thinAt3L1 : max 0 (thin 3 1) ≤ cutoffQ5 0 0 1 := by decide +kernel
theorem thinAt3L2 : max 0 (thin 3 2) ≤ cutoffQ5 0 0 2 := by decide +kernel
theorem thinAt3L3 : max 0 (thin 3 3) ≤ cutoffQ5 0 0 3 := by decide +kernel
theorem thinAt3L4 : max 0 (thin 3 4) ≤ cutoffQ5 0 0 4 := by decide +kernel
theorem thinAt3L5 : max 0 (thin 3 5) ≤ cutoffQ5 0 0 5 := by decide +kernel
theorem thinAt3 (l : Fin 6) : max 0 (thin 3 l.val) ≤ cutoffQ5 0 0 l.val := by
  fin_cases l
  · exact thinAt3L0
  · exact thinAt3L1
  · exact thinAt3L2
  · exact thinAt3L3
  · exact thinAt3L4
  · exact thinAt3L5
theorem checkThin : ∀ i : Fin 3, ∀ d : Fin 4, ∀ l : Fin 6,
    max 0 (thin d l.val) ≤ cutoffQ5 i 0 l.val := by
  have same : ∀ i : Fin 3,∀ l : Fin 6,cutoffQ5 i 0 l.val = cutoffQ5 0 0 l.val := by decide +kernel
  intro i d l
  rw [same i l]
  fin_cases d
  · exact thinAt0 l
  · exact thinAt1 l
  · exact thinAt2 l
  · exact thinAt3 l

theorem initialCheck : ∀ i,localStart i := by
  intro i d l
  rw [thinEq]
  exact checkThin i d l

theorem billQ5 : finalInvoice ≤ 362714329 / 10^9 := by decide +kernel





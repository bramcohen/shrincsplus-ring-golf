import Uniform2754ChainWarmProofTraceEndUpper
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

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
namespace RoundedRates
namespace Send
open PhysicalSum.ChainRim.Temperature (joint)

theorem bandMin {n : ℕ} {f g : ℕ → ℚ} (h : ∀ i≤n, f i ≤ g i) :
    banded n (min n 2) f ≤ banded n (min n 2) g := by
  unfold banded lift scan
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit;positivity)
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit;positivity)
  apply h
  simp only [mem_range] at hi hj
  omega

theorem peakMin {n : ℕ} {f g : ℕ → ℚ} (h : ∀ i≤n, f i ≤ g i) :
    peak n f ≤ peak n g := by
  apply max_le (peakNN ..)
  apply Finset.sup'_le
  intro t ht
  have e := Nat.lt_succ_iff.mp (mem_range.mp ht)
  exact (h t e).trans (peakUpper _ e)

theorem tailUpper {C : WarmCore.Cube} (c : EndOK C)
    {q r v : ℕ} (hq : q≤28) (d : Fin 4) (m : Mask) (h : v≤r) (hr : r≤q) :
    Tight.tailCost sharedRaw.expand q 26 d target r v m ≤
      Tight.tailCost sharedRaw.expand q 26 d (Send.endPrice C) r v m := by
  apply sum_le_sum
  intro w _
  apply bandMin
  intro n hn
  split
  · apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_right _ (le_max_left ..)
    apply peakMin
    intro t ht
    exact endBound c w (by omega : v+n≤28) ht (Nat.lt_succ_iff.mp (mem_range.mp hj))
  exact le_rfl

theorem looseUpper {B C : WarmCore.Cube} (b : MidOK B) (c : EndOK C)
    {q : ℕ} (hq : q≤28) (d : Fin 4) {l : ℕ} (hl : l≤q) :
    RoundedRates.terminal q d (.inr l) ≤
      max 0 (Tight.roughCost sharedRaw.expand q 26 d (midPrice B) (Send.endPrice C) l) := by
  simp only [RoundedRates.terminal,eval,loose]
  apply max_le_max le_rfl
  apply sum_le_sum
  intro m _
  apply bandMin
  intro n hn
  split
  · apply sum_le_sum
    intro j hj
    have h : j≤l+n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have e := tailUpper c hq d m h (by omega)
    refine mul_le_mul ?_ (max_le_max le_rfl e) (le_max_left ..) (peakNN ..)
    apply peakMin
    intro t ht
    have lq : l+n≤28 := by omega
    exact add_le_add (midBound b m lq ht h false) (midBound b m lq ht h true)
  exact le_rfl

#print axioms looseUpper

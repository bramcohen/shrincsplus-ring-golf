import Uniform2754LightGroupTickets
import Uniform2754LightMenuPeak
import Uniform2754LightGroupKeys

/-! UNTESTED. The front table is independent of the output mask.
The back table only distinguishes zero from positive shifts. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
open _root_.Uniform2754.LightCost (sumTo)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

namespace FeeArrays

open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift

def front (q : ℕ) (d : Fin 4) (b : ℕ) (m : Mask) (r : ℕ) : Side :=
  fun big z i => if r = 0 then initialRows q d (q-b) m big z 0 i else
    FitMenu.peak (fun t => initialRows4 (r+t) q d (q-b) m big z 0 i) (min r (q-b-r)+1)

def back (q : ℕ) (shift : Bool) (lim v a : ℕ) : Side :=
  fun big e j =>
    let w := LightMaskList.maskOf v
    let k := indexLimit v lim
    if shift then finalRows4 q k w big e a j else finalRows q k w big e a j

private theorem peak_sup (f : ℕ → ℕ) (n : ℕ) :
    FitMenu.peak f n = (range n).sup f := by
  apply le_antisymm
  · rw [FitMenu.peak_le]
    intro i hi
    exact Finset.le_sup (f := f) (mem_range.mpr hi)
  · rw [Finset.sup_le_iff]
    intro i hi
    exact (FitMenu.peak_le f n _).mp le_rfl i (mem_range.mp hi)

theorem pair_eq (q : ℕ) (d : Fin 4) (b : ℕ) (m : Mask) (r lim v D j a : ℕ)
    (hv : v < 16) (hd : D+a ≤ q) :
    contraction q D j a (front q d b m r) (back q (decide (r ≠ 0)) lim v a) =
      if r = 0 then integerGroup q d b lim m (LightMaskList.maskOf v) D j a
      else integerGroupG r q d b lim m (LightMaskList.maskOf v) D j a := by
  rw [contraction_eq _ _ _ _ _ _ hd]
  have key : indexLimit v lim = lateClass (LightMaskList.maskOf v) lim :=
    (indexLimit_eq v lim hv).trans (groupKey_eq _ _)
  by_cases h : r = 0
  · have shift : decide (r ≠ 0) = false := by simp [h]
    unfold front back
    simp only [if_pos h, shift, Bool.false_eq_true, if_false, key, integerGroup]
  · have shift : decide (r ≠ 0) = true := decide_eq_true h
    unfold front back
    simp only [if_neg h, shift, eq_self, if_true, key, integerGroupG, groupInitial, peak_sup]

#print axioms pair_eq
end FeeArrays
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

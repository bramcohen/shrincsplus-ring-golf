import Uniform2754LightGroupDot
import Uniform2754LightMaskList

/-! UNTESTED. A zero lane skips a whole mask dot. Within a live
lane, zero rank weights skip their group coefficients. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
open Reuse WideFinal
noncomputable section
set_option maxHeartbeats 2600000

def sparseGroup (G : GroupDigits) (D j a : ℕ) (w : Mask → ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun k =>
    let v := LightMaskList.maskOf k
    lanePay (w v) (fun _ => G v D j a)) 16

theorem sparseGroup_eq (G : GroupDigits) (D j a : ℕ) (w : Mask → ℕ) :
    sparseGroup G D j a w = groupDot G D j a w := by
  rw [groupDot, LightMaskList.sum_masks]
  simp only [sparseGroup, lightSumTo_eq, lanePay_eq]

def sparseLow (G : GroupDigits) (q b s D gap c : ℕ) (w : Mask → ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun a =>
    _root_.Uniform2754.LightCost.sumTo (fun j => lanePay (laneCore q gap (D+a) c j) fun _ =>
      sparseGroup G D j a w * (D.factorial * (q-s-b).descFactorial a)) (q+1)) (q-s-b+1)

def sparseHigh (G : GroupDigits) (q b s D : ℕ) (w : Mask → ℕ) :=
  _root_.Uniform2754.LightCost.sumTo (fun a => sparseGroup G D 0 a w * (D.factorial * (q-s-b).descFactorial a) *
    (denominator 0 * 2048^(4*q-(D+a)))) (q-s-b+1)

variable {r q : ℕ} {d : Fin 4} {b : ℕ} {m : Mask} {G : GroupDigits}

theorem coreRow_le_sparse (s p D gap c : ℕ) (w : Mask → ℕ)
    (ok : GroupDigitsBound r q d b (laneLimit q (s+p)) m G)
    (hs : s+b ≤ q) (hd : D ≤ b) :
    coreRow r q d m b s p D gap c w ≤ sparseLow G q b s D gap c w := by
  refine le_of_le_of_eq (coreRow_le_dot s p D gap c w ok hs hd) ?_
  simp only [sparseLow, lightSumTo_eq, lanePay_eq, sparseGroup_eq]
  refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
  exact Nat.mul_comm _ _

theorem highRow_le_sparse (s p D : ℕ) (w : Mask → ℕ)
    (ok : GroupDigitsBound r q d b (laneLimit q (s+p)) m G)
    (hs : s+b ≤ q) (hd : D ≤ b) :
    highRow r q d m b s p D w ≤ sparseHigh G q b s D w := by
  simpa only [sparseHigh, lightSumTo_eq, sparseGroup_eq] using highRow_le_dot s p D w ok hs hd

#print axioms coreRow_le_sparse
#print axioms highRow_le_sparse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

import Uniform2754ChainRadiusProofJointShiftLightRow
import Uniform2754ChainRadiusProofJointShiftLightReduce
import Uniform2754ChainRadiusProofJointShiftLightDepth3
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000




open PhysicalSum.ChainRim
namespace WideFinal


set_option maxHeartbeats 4500000




open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP


set_option maxHeartbeats 7500000
set_option maxRecDepth 44000


open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift






open Wide.History2754.Draws




section
def quoteFees (R n : ℕ) (d : Fin 4) (l : Mask) (r b s A : ℕ) : OwnerFee :=
  fun p t a D k => topDiv (joinedTable r n d l s b A p t a D k) R (LatePair.Joint.common (2^500) n)

theorem quoteFeesEq (R n : ℕ) (d : Fin 4) (l : Mask) (r b s A : ℕ) :
    quoteFees R n d l r b s A = cubeFees R n d l r b s A := by
  funext p t a D k
  simp only [quoteFees,cubeFees,joinedTableEq]

theorem quoted (R n : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) (r L : ℕ)
    (ok : emptyFront r n d (n-w.k) m L) :
    cached R n d w s m r ≤ cutLanes n d w (n-w.k) L (quoteFees R n d m r (n-w.k) s w.x) := by
  rw [quoteFeesEq]
  exact cutCube _ _ _ _ _ _ _ _ ok

#print axioms quoted
end

theorem bareRankZero : ∀ v : Mask, v ≠ univ → cubeRank 0 v 0 0 0 = 0 := by decide +kernel

theorem rearFree (d : Fin 4) (b lim : ℕ) (l : Mask) (D j a : ℕ) (ok : D+a≤3) :
    integerGroup 3 d b lim l univ D j a = 0 := by
  simp only [integerGroup,sparseCell,loopEq]
  refine sum_eq_zero fun B _ => sum_eq_zero fun r _ => sum_eq_zero fun x _ =>
    sum_eq_zero fun h hh => ?_
  rw [mem_range] at hh
  split
  · have z := rearThree (lateClass univ lim) B.high (D-x+a+r) (by omega)
    simp only [z,raiseTicket,zero_mul,mul_zero]
  rfl

theorem emptyQuote (R : ℕ) (d : Fin 4) (l : Mask) (b A D k : ℕ) (a : Bool)
    (ok : D+(neutral 3 d 0 0 b A 0 0 0).ctx.extra ≤ 3) :
    quoteFees R 3 d l 0 b 0 A 0 0 a D k = 0 := by
  rw [quoteFeesEq]
  unfold cubeFees
  suffices h : cubeTable 0 3 d l 0 b A 0 0 a D k = 0 by rw [h,zeroTop]
  simp only [cubeTable,sumTo_eq,multiplyEq,if_true,show (if a then 0 else (0:ℕ)-1)=0 by simp]
  refine sum_eq_zero fun v _ => sum_eq_zero fun j _ => ?_
  by_cases hj : j = 0
  · subst j
    by_cases hv : v = univ
    · subst v
      refine mul_eq_zero_of_right _ (sum_eq_zero fun c hc => sum_eq_zero fun i _ => ?_)
      rw [mem_range] at hc
      simp only [dotDigit,rearFree d b _ l D i c (by omega),zero_mul]
    rw [bareRankZero _ hv,zero_mul]
  · simp [cubeRank,hj]

theorem quoteSample : quoteFees (2^500) 3 0 {0} 0 2 0 0 0 0 true 2 0 = 0 :=
  emptyQuote _ _ _ _ _ _ _ _ (by decide +kernel)

#print axioms quoteSample
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius

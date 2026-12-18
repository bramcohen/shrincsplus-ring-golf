import Uniform2754OutsideTripleTwoPrice
import Uniform2754OutsideTripleAudit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.TwoCut
open Contacts Batch Finset Tensor
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

def rates : Rates := fun k i => combined (i.val+1) * guardRate (fun _ => 3) k i

theorem total : smallBill deepRate ≤ tableCost rates := by
  apply tableMono
  intro k i
  unfold rates guardRate
  split
  · refine le_trans ?_ (priced k (n:=i.val+1) (by omega))
    change deepRate k (i.val+1) ≤ avg (External.regular k (i.val+1))
    rw [regularSplit,nonsimple]
    exact le_trans (le_add_of_nonneg_left (paidNonneg ..)) (le_add_of_nonneg_right (paidNonneg ..))
  · rename_i h
    change ¬3 ≤ i.val+1 at h
    rw [tiny k (i.val+1) (by omega),mul_zero]

theorem number : tableCost rates * 10^6 ≤ 383034 * 10^26 := by decide +kernel
theorem residual : totalResidual ≤ tableCost rates := by
  have p : 0 ≤ actualThree := by
    apply sum_nonneg
    intro j _
    unfold tableCost
    apply sum_nonneg
    intro k _
    apply sum_nonneg
    intro i _
    refine mul_nonneg (by unfold Load.commonPrice Load.common; positivity) ?_
    unfold physicalThree
    split_ifs <;> first | exact le_rfl | exact paidNonneg ..
  have f : 0 ≤ tableCost actualFour := by
    unfold tableCost
    apply sum_nonneg
    intro k _
    apply sum_nonneg
    intro i _
    refine mul_nonneg (by unfold Load.commonPrice Load.common; positivity) ?_
    unfold actualFour
    split
    · exact le_rfl
    exact sum_nonneg (fun _ _ => paidNonneg ..)
  have h := total
  rw [actual_split, actualSplit] at h
  exact le_trans (le_add_of_nonneg_left p) ((le_add_of_nonneg_left f).trans h)

theorem residualNumber : totalResidual * 10^6 ≤ 383034 * 10^26 :=
  (mul_le_mul_of_nonneg_right residual (by norm_num : (0:ℚ) ≤ 10^6)).trans number
theorem whole : tableCost otherLayers * 10^6 ≤ 383034 * 10^26 := by
  have f : 0 ≤ tableCost actualFour := by
    unfold tableCost
    apply sum_nonneg
    intro k _
    apply sum_nonneg
    intro i _
    refine mul_nonneg (by unfold Load.commonPrice Load.common; positivity) ?_
    unfold actualFour
    split
    · exact le_rfl
    exact sum_nonneg (fun _ _ => paidNonneg ..)
  have g := total
  rw [actual_split] at g
  exact (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left f).trans g)
    (by norm_num : (0:ℚ) ≤ 10^6)).trans number

theorem signed : (∑ j ∈ outsideFour,outsideDelta j) ≤
    383034 * 10^26 - 223761/100 := by
  have h := whole
  rw [outsideSigned] at h
  exact le_sub_iff_add_le.mpr ((add_comm _ _).le.trans h)

#print axioms signed
#print axioms residualNumber
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.TwoCut

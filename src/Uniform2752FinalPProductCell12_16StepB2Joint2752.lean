import Uniform2752FinalPProductCell12_16JointWF42752
import ShrinkJoint2752
import Uniform2752FinalPProductCell12_16StepB2Scalar2752Part0
import Uniform2752FinalPProductCell12_16StepB2Scalar2752Part1
import Uniform2752FinalPProductCell12_16StepB2Scalar2752Part2
import Uniform2752FinalPProductCell12_16StepB2Scalar2752Part3
import ShrinkTrieJoin2752
import ShrinkTrieCache2752
import ShrinkMetaBank2752

/-! Shrink2752.md, Fuse packed comparisons and current well-formedness. -/
namespace Uniform2754.ChainDetailed.Product.Cell12_16.JointProbe
open Uniform2754.ChainDetailed.Product.Cell12_16.ScalarProbe (fastLeaf valid part0 part1 part2 part3)
open Uniform2754.ChainDetailed.Product.Cell12_16.SparseProbe (slotBank slotLeaf top)
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.CellCommon.Sparse
open Uniform2754.ChainDetailed.Product.SharedEBank
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 100000

theorem slot_ok : audit slotLeaf 15 0 1 slotBank = true := by
  have hleaf : fastLeaf = slotLeaf :=
    Convolution.scalarLeaf_eq (q := 12) (u := 16) (capN := 9) (next := bank4_12_16)
      15 (by decide) checkRankInv9_ok wf_ok_4
      (shared_metadata9 12 16 3 stateBankCell (by decide) (by decide))
  rw [← hleaf]
  have h : checkRange 0 256 valid = true :=
    checkRange_of_cuts [64, 128, 192, 256] 0 (by decide)
      ⟨part0, part1, part2, part3, trivial⟩
  refine audit_join fastLeaf 7 8 slotBank 0 1 top fun i hi => ?_
  rw [Nat.one_mul, Nat.zero_add, Nat.one_mul]
  exact checkRange_zero h hi

#print axioms slot_ok
private abbrev PF3 : ℕ → Bool := (joint 12 16 9 15 rad12_16 quota12_16 stateBankCell 3 slotBank bank3_12_16)
private abbrev SF3 (a b : ℕ) : Prop := checkRange a b PF3 = true
private theorem sF3_0 : SF3 0 31 := by decide +kernel
private theorem sF3_1 : SF3 31 51 := by decide +kernel
private theorem sF3_2 : SF3 51 84 := by decide +kernel
private theorem sF3_3 : SF3 84 116 := by decide +kernel
private theorem sF3_4 : SF3 116 149 := by decide +kernel
private theorem sF3_5 : SF3 149 190 := by decide +kernel
private theorem sF3_6 : SF3 190 243 := by decide +kernel
private theorem sF3_7 : SF3 243 272 := by decide +kernel
private theorem sF3_8 : SF3 272 300 := by decide +kernel
private theorem sF3_9 : SF3 300 342 := by decide +kernel
private theorem sF3_10 : SF3 342 402 := by decide +kernel
private theorem sF3_11 : SF3 402 435 := by decide +kernel
private theorem sF3_12 : SF3 435 477 := by decide +kernel
private theorem sF3_13 : SF3 477 530 := by decide +kernel
private theorem sF3_14 : SF3 530 594 := by decide +kernel
private theorem sF3_15 : SF3 594 656 := by decide +kernel
private theorem sF3_16 : SF3 656 720 := by decide +kernel
private theorem sF3_17 : SF3 720 747 := by decide +kernel
private theorem sF3_18 : SF3 747 780 := by decide +kernel
private theorem sF3_19 : SF3 780 813 := by decide +kernel
private theorem sF3_20 : SF3 813 857 := by decide +kernel
private theorem sF3_21 : SF3 857 907 := by decide +kernel
private theorem sF3_22 : SF3 907 942 := by decide +kernel
private theorem sF3_23 : SF3 942 1006 := by decide +kernel
private theorem sF3_24 : SF3 1006 1044 := by decide +kernel
private theorem sF3_25 : SF3 1044 1107 := by decide +kernel
private theorem sF3_26 : SF3 1107 1171 := by decide +kernel
private theorem sF3_27 : SF3 1171 1235 := by decide +kernel
private theorem sF3_28 : SF3 1235 1269 := by decide +kernel
private theorem sF3_29 : SF3 1269 1330 := by decide +kernel
private theorem sF3_30 : SF3 1330 1372 := by decide +kernel
private theorem sF3_31 : SF3 1372 1432 := by decide +kernel
private theorem sF3_32 : SF3 1432 1496 := by decide +kernel
private theorem sF3_33 : SF3 1496 1560 := by decide +kernel
private theorem sF3_34 : SF3 1560 1610 := by decide +kernel
private theorem sF3_35 : SF3 1610 1674 := by decide +kernel
private theorem sF3_36 : SF3 1674 1738 := by decide +kernel
private theorem sF3_37 : SF3 1738 1802 := by decide +kernel
private theorem sF3_38 : SF3 1802 1866 := by decide +kernel
private theorem sF3_39 : SF3 1866 1930 := by decide +kernel
private theorem sF3_40 : SF3 1930 1994 := by decide +kernel
private theorem sF3_41 : SF3 1994 2002 := by decide +kernel
private theorem step_fast_3 : checkRange 0 2002 (joint 12 16 9 15 rad12_16 quota12_16 stateBankCell 3 slotBank bank3_12_16) = true :=
  checkRange_of_cuts [31, 51, 84, 116, 149, 190, 243, 272, 300, 342, 402, 435, 477, 530, 594, 656, 720, 747, 780, 813, 857, 907, 942, 1006, 1044, 1107, 1171, 1235, 1269, 1330, 1372, 1432, 1496, 1560, 1610, 1674, 1738, 1802, 1866, 1930, 1994, 2002] 0 (by decide)
    ⟨sF3_0, sF3_1, sF3_2, sF3_3, sF3_4, sF3_5, sF3_6, sF3_7, sF3_8, sF3_9, sF3_10, sF3_11, sF3_12, sF3_13, sF3_14, sF3_15, sF3_16, sF3_17, sF3_18, sF3_19, sF3_20, sF3_21, sF3_22, sF3_23, sF3_24, sF3_25, sF3_26, sF3_27, sF3_28, sF3_29, sF3_30, sF3_31, sF3_32, sF3_33, sF3_34, sF3_35, sF3_36, sF3_37, sF3_38, sF3_39, sF3_40, sF3_41, trivial⟩

private theorem joint_checks :
    checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 3 bank3_12_16) = true ∧
    checkRange 0 2002 (sparseStep 12 16 9 15 rad12_16 quota12_16 stateBankCell 3 slotBank bank3_12_16) = true :=
  split_joint 12 16 9 15 rad12_16 quota12_16 stateBankCell 3 slotBank bank3_12_16 2002 step_fast_3

theorem wf_ok_3 : checkRange 0 2002 (checkWellFormedAt 12 stateBankCell 3 bank3_12_16) = true :=
  joint_checks.1

#print axioms joint_checks
#print axioms wf_ok_3
theorem step_block_3 : checkRange 0 2002 (checkStepAt 12 16 9 rad12_16 quota12_16 stateBankCell sharedEBank panelOnes panelMask 3 bank3_12_16 bank4_12_16) = true :=
  sparse_range 12 16 9 15 rad12_16 quota12_16 stateBankCell sharedEBank 3 slotBank bank3_12_16 bank4_12_16 checkRankInv9_ok slot_ok (shared_metadata9 12 16 3 stateBankCell (by decide) (by decide)) joint_checks.2

#print axioms sF3_0
#print axioms sF3_1
#print axioms sF3_2
#print axioms sF3_3
#print axioms sF3_4
#print axioms sF3_5
#print axioms sF3_6
#print axioms sF3_7
#print axioms sF3_8
#print axioms sF3_9
#print axioms sF3_10
#print axioms sF3_11
#print axioms sF3_12
#print axioms sF3_13
#print axioms sF3_14
#print axioms sF3_15
#print axioms sF3_16
#print axioms sF3_17
#print axioms sF3_18
#print axioms sF3_19
#print axioms sF3_20
#print axioms sF3_21
#print axioms sF3_22
#print axioms sF3_23
#print axioms sF3_24
#print axioms sF3_25
#print axioms sF3_26
#print axioms sF3_27
#print axioms sF3_28
#print axioms sF3_29
#print axioms sF3_30
#print axioms sF3_31
#print axioms sF3_32
#print axioms sF3_33
#print axioms sF3_34
#print axioms sF3_35
#print axioms sF3_36
#print axioms sF3_37
#print axioms sF3_38
#print axioms sF3_39
#print axioms sF3_40
#print axioms sF3_41
#print axioms step_fast_3
#print axioms step_block_3
end Uniform2754.ChainDetailed.Product.Cell12_16.JointProbe

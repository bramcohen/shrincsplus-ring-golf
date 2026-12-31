import Uniform2752FinalPProductRankCertK_5_2_F0
import Uniform2752FinalPProductRankCertK_5_2_F1
import Uniform2752FinalPProductRankCertK_5_2_F2
import Uniform2752FinalPProductRankCertK_5_2_F3
import Uniform2752FinalPProductRankCertK_5_2_F4
import Uniform2752FinalPProductRankCertKStore
import Uniform2752FinalPProductRankCertKCorners5
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option simprocs false in
theorem accumK_5_2 : accumCornersK 152 2600 5 2 0 6 = encS 152 2600 (SK_5_2.getD 29 default) := by
 unfold accumCornersK buildCornersC
 rw [show List.range (shapeCap 5 + 2) = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
 simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
  cornersAtK_5_0, cornersAtK_5_1, cornersAtK_5_2, cornersAtK_5_3, cornersAtK_5_4, cornersAtK_5_5, cornersAtK_5_6, cornersAtK_5_7, cornersAtK_5_8, List.append_assoc, List.foldl_append]
 rw [foldK_5_2_0, foldK_5_2_1, foldK_5_2_2, foldK_5_2_3, foldK_5_2_4, foldK_5_2_5, foldK_5_2_6, foldK_5_2_7, foldK_5_2_8, foldK_5_2_9, foldK_5_2_10, foldK_5_2_11, foldK_5_2_12, foldK_5_2_13, foldK_5_2_14, foldK_5_2_15, foldK_5_2_16, foldK_5_2_17, foldK_5_2_18, foldK_5_2_19, foldK_5_2_20, foldK_5_2_21, foldK_5_2_22, foldK_5_2_23, foldK_5_2_24, foldK_5_2_25, foldK_5_2_26, foldK_5_2_27, foldK_5_2_28, foldK_5_2_29]
#print axioms accumK_5_2
theorem grpK_5_2_0_0 :
  checkOneGroup 5 0 (0 + 0) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 0 = true := by
 decide +kernel
#print axioms grpK_5_2_0_0
theorem grpK_5_2_0_1 :
  checkOneGroup 5 1 (0 + 0) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 0 = true := by
 decide +kernel
#print axioms grpK_5_2_0_1
theorem grpK_5_2_0_2 :
  checkOneGroup 5 2 (0 + 0) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 0 = true := by
 decide +kernel
#print axioms grpK_5_2_0_2
theorem grpK_5_2_1_0 :
  checkOneGroup 5 0 (0 + 1) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 1 = true := by
 decide +kernel
#print axioms grpK_5_2_1_0
theorem grpK_5_2_1_1 :
  checkOneGroup 5 1 (0 + 1) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 1 = true := by
 decide +kernel
#print axioms grpK_5_2_1_1
theorem grpK_5_2_1_2 :
  checkOneGroup 5 2 (0 + 1) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 1 = true := by
 decide +kernel
#print axioms grpK_5_2_1_2
theorem grpK_5_2_2_0 :
  checkOneGroup 5 0 (0 + 2) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 2 = true := by
 decide +kernel
#print axioms grpK_5_2_2_0
theorem grpK_5_2_2_1 :
  checkOneGroup 5 1 (0 + 2) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 2 = true := by
 decide +kernel
#print axioms grpK_5_2_2_1
theorem grpK_5_2_2_2 :
  checkOneGroup 5 2 (0 + 2) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 2 = true := by
 decide +kernel
#print axioms grpK_5_2_2_2
theorem grpK_5_2_3_0 :
  checkOneGroup 5 0 (0 + 3) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 3 = true := by
 decide +kernel
#print axioms grpK_5_2_3_0
theorem grpK_5_2_3_1 :
  checkOneGroup 5 1 (0 + 3) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 3 = true := by
 decide +kernel
#print axioms grpK_5_2_3_1
theorem grpK_5_2_3_2 :
  checkOneGroup 5 2 (0 + 3) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 3 = true := by
 decide +kernel
#print axioms grpK_5_2_3_2
theorem grpK_5_2_4_0 :
  checkOneGroup 5 0 (0 + 4) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 4 = true := by
 decide +kernel
#print axioms grpK_5_2_4_0
theorem grpK_5_2_4_1 :
  checkOneGroup 5 1 (0 + 4) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 4 = true := by
 decide +kernel
#print axioms grpK_5_2_4_1
theorem grpK_5_2_4_2 :
  checkOneGroup 5 2 (0 + 4) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 4 = true := by
 decide +kernel
#print axioms grpK_5_2_4_2
theorem grpK_5_2_5_0 :
  checkOneGroup 5 0 (0 + 5) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 5 = true := by
 decide +kernel
#print axioms grpK_5_2_5_0
theorem grpK_5_2_5_1 :
  checkOneGroup 5 1 (0 + 5) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 5 = true := by
 decide +kernel
#print axioms grpK_5_2_5_1
theorem grpK_5_2_5_2 :
  checkOneGroup 5 2 (0 + 5) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 5 = true := by
 decide +kernel
#print axioms grpK_5_2_5_2
theorem grpK_5_2_6_0 :
  checkOneGroup 5 0 (0 + 6) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 6 = true := by
 decide +kernel
#print axioms grpK_5_2_6_0
theorem grpK_5_2_6_1 :
  checkOneGroup 5 1 (0 + 6) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 6 = true := by
 decide +kernel
#print axioms grpK_5_2_6_1
theorem grpK_5_2_6_2 :
  checkOneGroup 5 2 (0 + 6) 2 (shapeRadix 5) (finishD 2 0 (SK_5_2.getD 29 default).1).1 (finishD 2 0 (SK_5_2.getD 29 default).1).2 6 = true := by
 decide +kernel
#print axioms grpK_5_2_6_2
theorem accK_5_2 : checkFromAcc 5 2 0 6 (finishD 2 0 (SK_5_2.getD 29 default).1) = true := by
 rw [checkFromAcc_eq_groups, show groupList 5 2 0 6 = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (5, 2), (6, 0), (6, 1), (6, 2)] from rfl]
 simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
 exact ⟨grpK_5_2_0_0, grpK_5_2_0_1, grpK_5_2_0_2, grpK_5_2_1_0, grpK_5_2_1_1, grpK_5_2_1_2, grpK_5_2_2_0, grpK_5_2_2_1, grpK_5_2_2_2, grpK_5_2_3_0, grpK_5_2_3_1, grpK_5_2_3_2, grpK_5_2_4_0, grpK_5_2_4_1, grpK_5_2_4_2, grpK_5_2_5_0, grpK_5_2_5_1, grpK_5_2_5_2, grpK_5_2_6_0, grpK_5_2_6_1, grpK_5_2_6_2⟩
#print axioms accK_5_2
theorem checkK_5_2 : checkFromStoreK 152 2600 5 2 0 6 (SK_5_2.getD 29 default) = true :=
 checkFromStoreK_of 152 2600 5 2 0 6 _ (by decide +kernel) (by decide +kernel)
  (by decide +kernel) accK_5_2
#print axioms checkK_5_2
theorem sliceK_5_2 : checkShapeSlice 5 2 0 6 = true := by
 refine checkShapeSliceK_sound 152 2600 5 2 0 6 ?_
 unfold checkShapeSliceK
 rw [accumK_5_2]
 exact checkFromStoreK_sound 152 2600 5 2 0 6 _ checkK_5_2
#print axioms sliceK_5_2
end Uniform2754.ChainDetailed.Product.RankCert

import Uniform2752FinalPProductRankCertK_5_1_F0
import Uniform2752FinalPProductRankCertK_5_1_F1
import Uniform2752FinalPProductRankCertK_5_1_F2
import Uniform2752FinalPProductRankCertK_5_1_F3
import Uniform2752FinalPProductRankCertK_5_1_F4
import Uniform2752FinalPProductRankCertKStore
import Uniform2752FinalPProductRankCertKCorners5
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option simprocs false in
theorem accumK_5_1 : accumCornersK 152 2376 5 1 0 7 = encS 152 2376 (SK_5_1.getD 29 default) := by
 unfold accumCornersK buildCornersC
 rw [show List.range (shapeCap 5 + 2) = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
 simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
  cornersAtK_5_0, cornersAtK_5_1, cornersAtK_5_2, cornersAtK_5_3, cornersAtK_5_4, cornersAtK_5_5, cornersAtK_5_6, cornersAtK_5_7, cornersAtK_5_8, List.append_assoc, List.foldl_append]
 rw [foldK_5_1_0, foldK_5_1_1, foldK_5_1_2, foldK_5_1_3, foldK_5_1_4, foldK_5_1_5, foldK_5_1_6, foldK_5_1_7, foldK_5_1_8, foldK_5_1_9, foldK_5_1_10, foldK_5_1_11, foldK_5_1_12, foldK_5_1_13, foldK_5_1_14, foldK_5_1_15, foldK_5_1_16, foldK_5_1_17, foldK_5_1_18, foldK_5_1_19, foldK_5_1_20, foldK_5_1_21, foldK_5_1_22, foldK_5_1_23, foldK_5_1_24, foldK_5_1_25, foldK_5_1_26, foldK_5_1_27, foldK_5_1_28, foldK_5_1_29]
#print axioms accumK_5_1
theorem grpK_5_1_0_0 :
  checkOneGroup 5 0 (0 + 0) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 0 = true := by
 decide +kernel
#print axioms grpK_5_1_0_0
theorem grpK_5_1_0_1 :
  checkOneGroup 5 1 (0 + 0) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 0 = true := by
 decide +kernel
#print axioms grpK_5_1_0_1
theorem grpK_5_1_0_2 :
  checkOneGroup 5 2 (0 + 0) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 0 = true := by
 decide +kernel
#print axioms grpK_5_1_0_2
theorem grpK_5_1_1_0 :
  checkOneGroup 5 0 (0 + 1) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 1 = true := by
 decide +kernel
#print axioms grpK_5_1_1_0
theorem grpK_5_1_1_1 :
  checkOneGroup 5 1 (0 + 1) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 1 = true := by
 decide +kernel
#print axioms grpK_5_1_1_1
theorem grpK_5_1_1_2 :
  checkOneGroup 5 2 (0 + 1) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 1 = true := by
 decide +kernel
#print axioms grpK_5_1_1_2
theorem grpK_5_1_2_0 :
  checkOneGroup 5 0 (0 + 2) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 2 = true := by
 decide +kernel
#print axioms grpK_5_1_2_0
theorem grpK_5_1_2_1 :
  checkOneGroup 5 1 (0 + 2) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 2 = true := by
 decide +kernel
#print axioms grpK_5_1_2_1
theorem grpK_5_1_2_2 :
  checkOneGroup 5 2 (0 + 2) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 2 = true := by
 decide +kernel
#print axioms grpK_5_1_2_2
theorem grpK_5_1_3_0 :
  checkOneGroup 5 0 (0 + 3) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 3 = true := by
 decide +kernel
#print axioms grpK_5_1_3_0
theorem grpK_5_1_3_1 :
  checkOneGroup 5 1 (0 + 3) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 3 = true := by
 decide +kernel
#print axioms grpK_5_1_3_1
theorem grpK_5_1_3_2 :
  checkOneGroup 5 2 (0 + 3) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 3 = true := by
 decide +kernel
#print axioms grpK_5_1_3_2
theorem grpK_5_1_4_0 :
  checkOneGroup 5 0 (0 + 4) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 4 = true := by
 decide +kernel
#print axioms grpK_5_1_4_0
theorem grpK_5_1_4_1 :
  checkOneGroup 5 1 (0 + 4) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 4 = true := by
 decide +kernel
#print axioms grpK_5_1_4_1
theorem grpK_5_1_4_2 :
  checkOneGroup 5 2 (0 + 4) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 4 = true := by
 decide +kernel
#print axioms grpK_5_1_4_2
theorem grpK_5_1_5_0 :
  checkOneGroup 5 0 (0 + 5) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 5 = true := by
 decide +kernel
#print axioms grpK_5_1_5_0
theorem grpK_5_1_5_1 :
  checkOneGroup 5 1 (0 + 5) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 5 = true := by
 decide +kernel
#print axioms grpK_5_1_5_1
theorem grpK_5_1_5_2 :
  checkOneGroup 5 2 (0 + 5) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 5 = true := by
 decide +kernel
#print axioms grpK_5_1_5_2
theorem grpK_5_1_6_0 :
  checkOneGroup 5 0 (0 + 6) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 6 = true := by
 decide +kernel
#print axioms grpK_5_1_6_0
theorem grpK_5_1_6_1 :
  checkOneGroup 5 1 (0 + 6) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 6 = true := by
 decide +kernel
#print axioms grpK_5_1_6_1
theorem grpK_5_1_6_2 :
  checkOneGroup 5 2 (0 + 6) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 6 = true := by
 decide +kernel
#print axioms grpK_5_1_6_2
theorem grpK_5_1_7_0 :
  checkOneGroup 5 0 (0 + 7) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 7 = true := by
 decide +kernel
#print axioms grpK_5_1_7_0
theorem grpK_5_1_7_1 :
  checkOneGroup 5 1 (0 + 7) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 7 = true := by
 decide +kernel
#print axioms grpK_5_1_7_1
theorem grpK_5_1_7_2 :
  checkOneGroup 5 2 (0 + 7) 1 (shapeRadix 5) (finishD 1 0 (SK_5_1.getD 29 default).1).1 (finishD 1 0 (SK_5_1.getD 29 default).1).2 7 = true := by
 decide +kernel
#print axioms grpK_5_1_7_2
theorem accK_5_1 : checkFromAcc 5 1 0 7 (finishD 1 0 (SK_5_1.getD 29 default).1) = true := by
 rw [checkFromAcc_eq_groups, show groupList 5 1 0 7 = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (5, 2), (6, 0), (6, 1), (6, 2), (7, 0), (7, 1), (7, 2)] from rfl]
 simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
 exact ⟨grpK_5_1_0_0, grpK_5_1_0_1, grpK_5_1_0_2, grpK_5_1_1_0, grpK_5_1_1_1, grpK_5_1_1_2, grpK_5_1_2_0, grpK_5_1_2_1, grpK_5_1_2_2, grpK_5_1_3_0, grpK_5_1_3_1, grpK_5_1_3_2, grpK_5_1_4_0, grpK_5_1_4_1, grpK_5_1_4_2, grpK_5_1_5_0, grpK_5_1_5_1, grpK_5_1_5_2, grpK_5_1_6_0, grpK_5_1_6_1, grpK_5_1_6_2, grpK_5_1_7_0, grpK_5_1_7_1, grpK_5_1_7_2⟩
#print axioms accK_5_1
theorem checkK_5_1 : checkFromStoreK 152 2376 5 1 0 7 (SK_5_1.getD 29 default) = true :=
 checkFromStoreK_of 152 2376 5 1 0 7 _ (by decide +kernel) (by decide +kernel)
  (by decide +kernel) accK_5_1
#print axioms checkK_5_1
theorem sliceK_5_1 : checkShapeSlice 5 1 0 7 = true := by
 refine checkShapeSliceK_sound 152 2376 5 1 0 7 ?_
 unfold checkShapeSliceK
 rw [accumK_5_1]
 exact checkFromStoreK_sound 152 2376 5 1 0 7 _ checkK_5_1
#print axioms sliceK_5_1
end Uniform2754.ChainDetailed.Product.RankCert

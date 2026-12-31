import Uniform2752FinalPProductRankCertK_1_1_F0
import Uniform2752FinalPProductRankCertKStore
import Uniform2752FinalPProductRankCertKCorners1
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option simprocs false in
theorem accumK_1_1 : accumCornersK 120 2120 1 1 0 7 = encS 120 2120 (SK_1_1.getD 7 default) := by
 unfold accumCornersK buildCornersC
 rw [show List.range (shapeCap 1 + 2) = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
 simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
  cornersAtK_1_0, cornersAtK_1_1, cornersAtK_1_2, cornersAtK_1_3, cornersAtK_1_4, cornersAtK_1_5, cornersAtK_1_6, cornersAtK_1_7, List.append_assoc, List.foldl_append]
 rw [foldK_1_1_0, foldK_1_1_1, foldK_1_1_2, foldK_1_1_3, foldK_1_1_4, foldK_1_1_5, foldK_1_1_6, foldK_1_1_7]
#print axioms accumK_1_1
theorem grpK_1_1_0_0 :
  checkOneGroup 1 0 (0 + 0) 1 (shapeRadix 1) (finishD 1 0 (SK_1_1.getD 7 default).1).1 (finishD 1 0 (SK_1_1.getD 7 default).1).2 0 = true := by
 decide +kernel
#print axioms grpK_1_1_0_0
theorem grpK_1_1_1_0 :
  checkOneGroup 1 0 (0 + 1) 1 (shapeRadix 1) (finishD 1 0 (SK_1_1.getD 7 default).1).1 (finishD 1 0 (SK_1_1.getD 7 default).1).2 1 = true := by
 decide +kernel
#print axioms grpK_1_1_1_0
theorem grpK_1_1_2_0 :
  checkOneGroup 1 0 (0 + 2) 1 (shapeRadix 1) (finishD 1 0 (SK_1_1.getD 7 default).1).1 (finishD 1 0 (SK_1_1.getD 7 default).1).2 2 = true := by
 decide +kernel
#print axioms grpK_1_1_2_0
theorem grpK_1_1_3_0 :
  checkOneGroup 1 0 (0 + 3) 1 (shapeRadix 1) (finishD 1 0 (SK_1_1.getD 7 default).1).1 (finishD 1 0 (SK_1_1.getD 7 default).1).2 3 = true := by
 decide +kernel
#print axioms grpK_1_1_3_0
theorem grpK_1_1_4_0 :
  checkOneGroup 1 0 (0 + 4) 1 (shapeRadix 1) (finishD 1 0 (SK_1_1.getD 7 default).1).1 (finishD 1 0 (SK_1_1.getD 7 default).1).2 4 = true := by
 decide +kernel
#print axioms grpK_1_1_4_0
theorem grpK_1_1_5_0 :
  checkOneGroup 1 0 (0 + 5) 1 (shapeRadix 1) (finishD 1 0 (SK_1_1.getD 7 default).1).1 (finishD 1 0 (SK_1_1.getD 7 default).1).2 5 = true := by
 decide +kernel
#print axioms grpK_1_1_5_0
theorem grpK_1_1_6_0 :
  checkOneGroup 1 0 (0 + 6) 1 (shapeRadix 1) (finishD 1 0 (SK_1_1.getD 7 default).1).1 (finishD 1 0 (SK_1_1.getD 7 default).1).2 6 = true := by
 decide +kernel
#print axioms grpK_1_1_6_0
theorem grpK_1_1_7_0 :
  checkOneGroup 1 0 (0 + 7) 1 (shapeRadix 1) (finishD 1 0 (SK_1_1.getD 7 default).1).1 (finishD 1 0 (SK_1_1.getD 7 default).1).2 7 = true := by
 decide +kernel
#print axioms grpK_1_1_7_0
theorem accK_1_1 : checkFromAcc 1 1 0 7 (finishD 1 0 (SK_1_1.getD 7 default).1) = true := by
 rw [checkFromAcc_eq_groups, show groupList 1 1 0 7 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0)] from rfl]
 simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
 exact ⟨grpK_1_1_0_0, grpK_1_1_1_0, grpK_1_1_2_0, grpK_1_1_3_0, grpK_1_1_4_0, grpK_1_1_5_0, grpK_1_1_6_0, grpK_1_1_7_0⟩
#print axioms accK_1_1
theorem checkK_1_1 : checkFromStoreK 120 2120 1 1 0 7 (SK_1_1.getD 7 default) = true :=
 checkFromStoreK_of 120 2120 1 1 0 7 _ (by decide +kernel) (by decide +kernel)
  (by decide +kernel) accK_1_1
#print axioms checkK_1_1
theorem sliceK_1_1 : checkShapeSlice 1 1 0 7 = true := by
 refine checkShapeSliceK_sound 120 2120 1 1 0 7 ?_
 unfold checkShapeSliceK
 rw [accumK_1_1]
 exact checkFromStoreK_sound 120 2120 1 1 0 7 _ checkK_1_1
#print axioms sliceK_1_1
end Uniform2754.ChainDetailed.Product.RankCert

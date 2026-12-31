import Uniform2752FinalPProductRankCertK_2_3_F0
import Uniform2752FinalPProductRankCertKStore
import Uniform2752FinalPProductRankCertKCorners2
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option simprocs false in
theorem accumK_2_3 : accumCornersK 128 2568 2 3 0 5 = encS 128 2568 (SK_2_3.getD 7 default) := by
 unfold accumCornersK buildCornersC
 rw [show List.range (shapeCap 2 + 2) = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
 simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
  cornersAtK_2_0, cornersAtK_2_1, cornersAtK_2_2, cornersAtK_2_3, cornersAtK_2_4, cornersAtK_2_5, cornersAtK_2_6, cornersAtK_2_7, List.append_assoc, List.foldl_append]
 rw [foldK_2_3_0, foldK_2_3_1, foldK_2_3_2, foldK_2_3_3, foldK_2_3_4, foldK_2_3_5, foldK_2_3_6, foldK_2_3_7]
#print axioms accumK_2_3
theorem grpK_2_3_0_0 :
  checkOneGroup 2 0 (0 + 0) 3 (shapeRadix 2) (finishD 3 0 (SK_2_3.getD 7 default).1).1 (finishD 3 0 (SK_2_3.getD 7 default).1).2 0 = true := by
 decide +kernel
#print axioms grpK_2_3_0_0
theorem grpK_2_3_1_0 :
  checkOneGroup 2 0 (0 + 1) 3 (shapeRadix 2) (finishD 3 0 (SK_2_3.getD 7 default).1).1 (finishD 3 0 (SK_2_3.getD 7 default).1).2 1 = true := by
 decide +kernel
#print axioms grpK_2_3_1_0
theorem grpK_2_3_2_0 :
  checkOneGroup 2 0 (0 + 2) 3 (shapeRadix 2) (finishD 3 0 (SK_2_3.getD 7 default).1).1 (finishD 3 0 (SK_2_3.getD 7 default).1).2 2 = true := by
 decide +kernel
#print axioms grpK_2_3_2_0
theorem grpK_2_3_3_0 :
  checkOneGroup 2 0 (0 + 3) 3 (shapeRadix 2) (finishD 3 0 (SK_2_3.getD 7 default).1).1 (finishD 3 0 (SK_2_3.getD 7 default).1).2 3 = true := by
 decide +kernel
#print axioms grpK_2_3_3_0
theorem grpK_2_3_4_0 :
  checkOneGroup 2 0 (0 + 4) 3 (shapeRadix 2) (finishD 3 0 (SK_2_3.getD 7 default).1).1 (finishD 3 0 (SK_2_3.getD 7 default).1).2 4 = true := by
 decide +kernel
#print axioms grpK_2_3_4_0
theorem grpK_2_3_5_0 :
  checkOneGroup 2 0 (0 + 5) 3 (shapeRadix 2) (finishD 3 0 (SK_2_3.getD 7 default).1).1 (finishD 3 0 (SK_2_3.getD 7 default).1).2 5 = true := by
 decide +kernel
#print axioms grpK_2_3_5_0
theorem accK_2_3 : checkFromAcc 2 3 0 5 (finishD 3 0 (SK_2_3.getD 7 default).1) = true := by
 rw [checkFromAcc_eq_groups, show groupList 2 3 0 5 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0)] from rfl]
 simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
 exact ⟨grpK_2_3_0_0, grpK_2_3_1_0, grpK_2_3_2_0, grpK_2_3_3_0, grpK_2_3_4_0, grpK_2_3_5_0⟩
#print axioms accK_2_3
theorem checkK_2_3 : checkFromStoreK 128 2568 2 3 0 5 (SK_2_3.getD 7 default) = true :=
 checkFromStoreK_of 128 2568 2 3 0 5 _ (by decide +kernel) (by decide +kernel)
  (by decide +kernel) accK_2_3
#print axioms checkK_2_3
theorem sliceK_2_3 : checkShapeSlice 2 3 0 5 = true := by
 refine checkShapeSliceK_sound 128 2568 2 3 0 5 ?_
 unfold checkShapeSliceK
 rw [accumK_2_3]
 exact checkFromStoreK_sound 128 2568 2 3 0 5 _ checkK_2_3
#print axioms sliceK_2_3
end Uniform2754.ChainDetailed.Product.RankCert

import Uniform2752FinalPProductRankCertK_1_4_F0
import Uniform2752FinalPProductRankCertKStore
import Uniform2752FinalPProductRankCertKCorners1
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product.RankCert
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000
set_option simprocs false in
theorem accumK_1_4 : accumCornersK 120 2784 1 4 0 4 = encS 120 2784 (SK_1_4.getD 7 default) := by
 unfold accumCornersK buildCornersC
 rw [show List.range (shapeCap 1 + 2) = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
 simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
  cornersAtK_1_0, cornersAtK_1_1, cornersAtK_1_2, cornersAtK_1_3, cornersAtK_1_4, cornersAtK_1_5, cornersAtK_1_6, cornersAtK_1_7, List.append_assoc, List.foldl_append]
 rw [foldK_1_4_0, foldK_1_4_1, foldK_1_4_2, foldK_1_4_3, foldK_1_4_4, foldK_1_4_5, foldK_1_4_6, foldK_1_4_7]
#print axioms accumK_1_4
theorem grpK_1_4_0_0 :
  checkOneGroup 1 0 (0 + 0) 4 (shapeRadix 1) (finishD 4 0 (SK_1_4.getD 7 default).1).1 (finishD 4 0 (SK_1_4.getD 7 default).1).2 0 = true := by
 decide +kernel
#print axioms grpK_1_4_0_0
theorem grpK_1_4_1_0 :
  checkOneGroup 1 0 (0 + 1) 4 (shapeRadix 1) (finishD 4 0 (SK_1_4.getD 7 default).1).1 (finishD 4 0 (SK_1_4.getD 7 default).1).2 1 = true := by
 decide +kernel
#print axioms grpK_1_4_1_0
theorem grpK_1_4_2_0 :
  checkOneGroup 1 0 (0 + 2) 4 (shapeRadix 1) (finishD 4 0 (SK_1_4.getD 7 default).1).1 (finishD 4 0 (SK_1_4.getD 7 default).1).2 2 = true := by
 decide +kernel
#print axioms grpK_1_4_2_0
theorem grpK_1_4_3_0 :
  checkOneGroup 1 0 (0 + 3) 4 (shapeRadix 1) (finishD 4 0 (SK_1_4.getD 7 default).1).1 (finishD 4 0 (SK_1_4.getD 7 default).1).2 3 = true := by
 decide +kernel
#print axioms grpK_1_4_3_0
theorem grpK_1_4_4_0 :
  checkOneGroup 1 0 (0 + 4) 4 (shapeRadix 1) (finishD 4 0 (SK_1_4.getD 7 default).1).1 (finishD 4 0 (SK_1_4.getD 7 default).1).2 4 = true := by
 decide +kernel
#print axioms grpK_1_4_4_0
theorem accK_1_4 : checkFromAcc 1 4 0 4 (finishD 4 0 (SK_1_4.getD 7 default).1) = true := by
 rw [checkFromAcc_eq_groups, show groupList 1 4 0 4 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]
 simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
 exact ⟨grpK_1_4_0_0, grpK_1_4_1_0, grpK_1_4_2_0, grpK_1_4_3_0, grpK_1_4_4_0⟩
#print axioms accK_1_4
theorem checkK_1_4 : checkFromStoreK 120 2784 1 4 0 4 (SK_1_4.getD 7 default) = true :=
 checkFromStoreK_of 120 2784 1 4 0 4 _ (by decide +kernel) (by decide +kernel)
  (by decide +kernel) accK_1_4
#print axioms checkK_1_4
theorem sliceK_1_4 : checkShapeSlice 1 4 0 4 = true := by
 refine checkShapeSliceK_sound 120 2784 1 4 0 4 ?_
 unfold checkShapeSliceK
 rw [accumK_1_4]
 exact checkFromStoreK_sound 120 2784 1 4 0 4 _ checkK_1_4
#print axioms sliceK_1_4
end Uniform2754.ChainDetailed.Product.RankCert

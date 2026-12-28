import Uniform2752FinalPProductRankCertK_4_4_F0
import Uniform2752FinalPProductRankCertK_4_4_F1
import Uniform2752FinalPProductRankCertK_4_4_F2
import Uniform2752FinalPProductRankCertK_4_4_F3
import Uniform2752FinalPProductRankCertK_4_4_F4
import Uniform2752FinalPProductRankCertK_4_4_F5
import Uniform2752FinalPProductRankCertK_4_4_F6
import Uniform2752FinalPProductRankCertK_4_4_F7
import Uniform2752FinalPProductRankCertKStore
import Uniform2752FinalPProductRankCertKCorners4

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): `sliceK_4_4 : checkShapeSlice 4 4 0 4 = true` through the
packed certificate `checkShapeSliceK 152 3048 4 4 0 4` and `checkShapeSliceK_sound`
(`Uniform2752FinalPProductRankCertKSound`). The corner list is cut into 46 runs of corner pieces
(at most 200 corners each; pieces in `Uniform2752FinalPProductRankCertKCorners4`). The packed state after each run is an entry of one of `SK_4_4_0`, `SK_4_4_1`, `SK_4_4_2`
(`Uniform2752FinalPProductRankCertK_4_4_D0`, `Uniform2752FinalPProductRankCertK_4_4_D1`, `Uniform2752FinalPProductRankCertK_4_4_D2`), checked run by run in `Uniform2752FinalPProductRankCertK_4_4_F0`, `Uniform2752FinalPProductRankCertK_4_4_F1`, `Uniform2752FinalPProductRankCertK_4_4_F2`, `Uniform2752FinalPProductRankCertK_4_4_F3`, `Uniform2752FinalPProductRankCertK_4_4_F4`, `Uniform2752FinalPProductRankCertK_4_4_F5`, `Uniform2752FinalPProductRankCertK_4_4_F6`, `Uniform2752FinalPProductRankCertK_4_4_F7`. `checkK_4_4` runs the final check on the stored last state
(`checkFromStoreK`: the bounds `2·lt < 2^152` and `2·ls < 2^3048`, balanced-digit form, then the accumulator
against `sharedEBank`, one declaration `grpK_4_4_k_r` per group of `groupList`), which implies the packed
final check by `checkFromStoreK_sound`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

set_option simprocs false in
theorem accumK_4_4 : accumCornersK 152 3048 4 4 0 4 = encS 152 3048 (SK_4_4_2.getD 9 default) := by
  unfold accumCornersK buildCornersC
  rw [show List.range (shapeCap 4 + 2) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    cornersAtK_4_0, cornersAtK_4_1, cornersAtK_4_2, cornersAtK_4_3, cornersAtK_4_4, cornersAtK_4_5, cornersAtK_4_6, cornersAtK_4_7, cornersAtK_4_8, cornersAtK_4_9, List.append_assoc, List.foldl_append]
  rw [foldK_4_4_0, foldK_4_4_1, foldK_4_4_2, foldK_4_4_3, foldK_4_4_4, foldK_4_4_5, foldK_4_4_6, foldK_4_4_7, foldK_4_4_8, foldK_4_4_9, foldK_4_4_10, foldK_4_4_11, foldK_4_4_12, foldK_4_4_13, foldK_4_4_14, foldK_4_4_15, foldK_4_4_16, foldK_4_4_17, foldK_4_4_18, foldK_4_4_19, foldK_4_4_20, foldK_4_4_21, foldK_4_4_22, foldK_4_4_23, foldK_4_4_24, foldK_4_4_25, foldK_4_4_26, foldK_4_4_27, foldK_4_4_28, foldK_4_4_29, foldK_4_4_30, foldK_4_4_31, foldK_4_4_32, foldK_4_4_33, foldK_4_4_34, foldK_4_4_35, foldK_4_4_36, foldK_4_4_37, foldK_4_4_38, foldK_4_4_39, foldK_4_4_40, foldK_4_4_41, foldK_4_4_42, foldK_4_4_43, foldK_4_4_44, foldK_4_4_45]
#print axioms accumK_4_4

theorem grpK_4_4_0_0 :
    checkOneGroup 4 0 (0 + 0) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 0 = true := by
  decide +kernel
#print axioms grpK_4_4_0_0

theorem grpK_4_4_0_1 :
    checkOneGroup 4 1 (0 + 0) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 0 = true := by
  decide +kernel
#print axioms grpK_4_4_0_1

theorem grpK_4_4_0_2 :
    checkOneGroup 4 2 (0 + 0) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 0 = true := by
  decide +kernel
#print axioms grpK_4_4_0_2

theorem grpK_4_4_1_0 :
    checkOneGroup 4 0 (0 + 1) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 1 = true := by
  decide +kernel
#print axioms grpK_4_4_1_0

theorem grpK_4_4_1_1 :
    checkOneGroup 4 1 (0 + 1) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 1 = true := by
  decide +kernel
#print axioms grpK_4_4_1_1

theorem grpK_4_4_1_2 :
    checkOneGroup 4 2 (0 + 1) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 1 = true := by
  decide +kernel
#print axioms grpK_4_4_1_2

theorem grpK_4_4_2_0 :
    checkOneGroup 4 0 (0 + 2) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 2 = true := by
  decide +kernel
#print axioms grpK_4_4_2_0

theorem grpK_4_4_2_1 :
    checkOneGroup 4 1 (0 + 2) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 2 = true := by
  decide +kernel
#print axioms grpK_4_4_2_1

theorem grpK_4_4_2_2 :
    checkOneGroup 4 2 (0 + 2) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 2 = true := by
  decide +kernel
#print axioms grpK_4_4_2_2

theorem grpK_4_4_3_0 :
    checkOneGroup 4 0 (0 + 3) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 3 = true := by
  decide +kernel
#print axioms grpK_4_4_3_0

theorem grpK_4_4_3_1 :
    checkOneGroup 4 1 (0 + 3) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 3 = true := by
  decide +kernel
#print axioms grpK_4_4_3_1

theorem grpK_4_4_3_2 :
    checkOneGroup 4 2 (0 + 3) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 3 = true := by
  decide +kernel
#print axioms grpK_4_4_3_2

theorem grpK_4_4_4_0 :
    checkOneGroup 4 0 (0 + 4) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 4 = true := by
  decide +kernel
#print axioms grpK_4_4_4_0

theorem grpK_4_4_4_1 :
    checkOneGroup 4 1 (0 + 4) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 4 = true := by
  decide +kernel
#print axioms grpK_4_4_4_1

theorem grpK_4_4_4_2 :
    checkOneGroup 4 2 (0 + 4) 4 (shapeRadix 4) (finishD 4 0 (SK_4_4_2.getD 9 default).1).1 (finishD 4 0 (SK_4_4_2.getD 9 default).1).2 4 = true := by
  decide +kernel
#print axioms grpK_4_4_4_2

theorem accK_4_4 : checkFromAcc 4 4 0 4 (finishD 4 0 (SK_4_4_2.getD 9 default).1) = true := by
  rw [checkFromAcc_eq_groups, show groupList 4 4 0 4 = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨grpK_4_4_0_0, grpK_4_4_0_1, grpK_4_4_0_2, grpK_4_4_1_0, grpK_4_4_1_1, grpK_4_4_1_2, grpK_4_4_2_0, grpK_4_4_2_1, grpK_4_4_2_2, grpK_4_4_3_0, grpK_4_4_3_1, grpK_4_4_3_2, grpK_4_4_4_0, grpK_4_4_4_1, grpK_4_4_4_2⟩
#print axioms accK_4_4

theorem checkK_4_4 : checkFromStoreK 152 3048 4 4 0 4 (SK_4_4_2.getD 9 default) = true :=
  checkFromStoreK_of 152 3048 4 4 0 4 _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) accK_4_4
#print axioms checkK_4_4

theorem sliceK_4_4 : checkShapeSlice 4 4 0 4 = true := by
  refine checkShapeSliceK_sound 152 3048 4 4 0 4 ?_
  unfold checkShapeSliceK
  rw [accumK_4_4]
  exact checkFromStoreK_sound 152 3048 4 4 0 4 _ checkK_4_4

#print axioms sliceK_4_4

end Uniform2754.ChainDetailed.Product.RankCert

import Uniform2752FinalPProductRankCertK_2_0_F0
import Uniform2752FinalPProductRankCertKStore
import Uniform2752FinalPProductRankCertKCorners2

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): `sliceK_2_0 : checkShapeSlice 2 0 0 8 = true` through the
packed certificate `checkShapeSliceK 120 1896 2 0 0 8` and `checkShapeSliceK_sound`
(`Uniform2752FinalPProductRankCertKSound`). The corner list is cut into 8 runs of corner pieces
(at most 700 corners each; pieces in `Uniform2752FinalPProductRankCertKCorners2`). The packed state after each run is an entry of `SK_2_0`
(`Uniform2752FinalPProductRankCertK_2_0_D`), checked run by run in `Uniform2752FinalPProductRankCertK_2_0_F0`. `checkK_2_0` runs the final check on the stored last state
(`checkFromStoreK`: the bounds `2·lt < 2^120` and `2·ls < 2^1896`, balanced-digit form, then the accumulator
against `sharedEBank`, one goal per group of `groupList`), which implies the packed
final check by `checkFromStoreK_sound`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

set_option simprocs false in
theorem accumK_2_0 : accumCornersK 120 1896 2 0 0 8 = encS 120 1896 (SK_2_0.getD 7 default) := by
  unfold accumCornersK buildCornersC
  rw [show List.range (shapeCap 2 + 2) = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    cornersAtK_2_0, cornersAtK_2_1, cornersAtK_2_2, cornersAtK_2_3, cornersAtK_2_4, cornersAtK_2_5, cornersAtK_2_6, cornersAtK_2_7, List.append_assoc, List.foldl_append]
  rw [foldK_2_0_0, foldK_2_0_1, foldK_2_0_2, foldK_2_0_3, foldK_2_0_4, foldK_2_0_5, foldK_2_0_6, foldK_2_0_7]
#print axioms accumK_2_0

theorem accK_2_0 : checkFromAcc 2 0 0 8 (finishD 0 0 (SK_2_0.getD 7 default).1) = true := by
  rw [checkFromAcc_eq_groups, show groupList 2 0 0 8 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel
#print axioms accK_2_0

theorem checkK_2_0 : checkFromStoreK 120 1896 2 0 0 8 (SK_2_0.getD 7 default) = true :=
  checkFromStoreK_of 120 1896 2 0 0 8 _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) accK_2_0
#print axioms checkK_2_0

theorem sliceK_2_0 : checkShapeSlice 2 0 0 8 = true := by
  refine checkShapeSliceK_sound 120 1896 2 0 0 8 ?_
  unfold checkShapeSliceK
  rw [accumK_2_0]
  exact checkFromStoreK_sound 120 1896 2 0 0 8 _ checkK_2_0

#print axioms sliceK_2_0

end Uniform2754.ChainDetailed.Product.RankCert

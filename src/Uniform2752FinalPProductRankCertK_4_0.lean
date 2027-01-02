import Uniform2752FinalPProductRankCertK_4_0_F0
import Uniform2752FinalPProductRankCertK_4_0_F1
import Uniform2752FinalPProductRankCertKStore
import Uniform2752FinalPProductRankCertKCorners4

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): `sliceK_4_0 : checkShapeSlice 4 0 0 8 = true` through the
packed certificate `checkShapeSliceK 144 2144 4 0 0 8` and `checkShapeSliceK_sound`
(`Uniform2752FinalPProductRankCertKSound`). The corner list is cut into 13 runs of corner pieces
(at most 700 corners each; pieces in `Uniform2752FinalPProductRankCertKCorners4`). The packed state after each run is an entry of `SK_4_0`
(`Uniform2752FinalPProductRankCertK_4_0_D`), checked run by run in `Uniform2752FinalPProductRankCertK_4_0_F0`, `Uniform2752FinalPProductRankCertK_4_0_F1`. `checkK_4_0` runs the final check on the stored last state
(`checkFromStoreK`: the bounds `2·lt < 2^144` and `2·ls < 2^2144`, balanced-digit form, then the accumulator
against `sharedEBank`, one goal per group of `groupList`), which implies the packed
final check by `checkFromStoreK_sound`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

set_option simprocs false in
theorem accumK_4_0 : accumCornersK 144 2144 4 0 0 8 = encS 144 2144 (SK_4_0.getD 12 default) := by
  unfold accumCornersK buildCornersC
  rw [show List.range (shapeCap 4 + 2) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    cornersAtK_4_0, cornersAtK_4_1, cornersAtK_4_2, cornersAtK_4_3, cornersAtK_4_4, cornersAtK_4_5, cornersAtK_4_6, cornersAtK_4_7, cornersAtK_4_8, cornersAtK_4_9, List.append_assoc, List.foldl_append]
  rw [foldK_4_0_0, foldK_4_0_1, foldK_4_0_2, foldK_4_0_3, foldK_4_0_4, foldK_4_0_5, foldK_4_0_6, foldK_4_0_7, foldK_4_0_8, foldK_4_0_9, foldK_4_0_10, foldK_4_0_11, foldK_4_0_12]
#print axioms accumK_4_0

theorem accK_4_0 : checkFromAcc 4 0 0 8 (finishD 0 0 (SK_4_0.getD 12 default).1) = true := by
  rw [checkFromAcc_eq_groups, show groupList 4 0 0 8 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel
#print axioms accK_4_0

theorem checkK_4_0 : checkFromStoreK 144 2144 4 0 0 8 (SK_4_0.getD 12 default) = true :=
  checkFromStoreK_of 144 2144 4 0 0 8 _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) accK_4_0
#print axioms checkK_4_0

theorem sliceK_4_0 : checkShapeSlice 4 0 0 8 = true := by
  refine checkShapeSliceK_sound 144 2144 4 0 0 8 ?_
  unfold checkShapeSliceK
  rw [accumK_4_0]
  exact checkFromStoreK_sound 144 2144 4 0 0 8 _ checkK_4_0

#print axioms sliceK_4_0

end Uniform2754.ChainDetailed.Product.RankCert

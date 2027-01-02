import Uniform2752FinalPProductRankCertK_5_1_F0
import Uniform2752FinalPProductRankCertK_5_1_F1
import Uniform2752FinalPProductRankCertK_5_1_F2
import Uniform2752FinalPProductRankCertK_5_1_F3
import Uniform2752FinalPProductRankCertK_5_1_F4
import Uniform2752FinalPProductRankCertKStore
import Uniform2752FinalPProductRankCertKCorners5

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): `sliceK_5_1 : checkShapeSlice 5 1 0 7 = true` through the
packed certificate `checkShapeSliceK 152 2376 5 1 0 7` and `checkShapeSliceK_sound`
(`Uniform2752FinalPProductRankCertKSound`). The corner list is cut into 30 runs of corner pieces
(at most 200 corners each; pieces in `Uniform2752FinalPProductRankCertKCorners5`). The packed state after each run is an entry of `SK_5_1`
(`Uniform2752FinalPProductRankCertK_5_1_D`), checked run by run in `Uniform2752FinalPProductRankCertK_5_1_F0`, `Uniform2752FinalPProductRankCertK_5_1_F1`, `Uniform2752FinalPProductRankCertK_5_1_F2`, `Uniform2752FinalPProductRankCertK_5_1_F3`, `Uniform2752FinalPProductRankCertK_5_1_F4`. `checkK_5_1` runs the final check on the stored last state
(`checkFromStoreK`: the bounds `2·lt < 2^152` and `2·ls < 2^2376`, balanced-digit form, then the accumulator
against `sharedEBank`, one goal per group of `groupList`), which implies the packed
final check by `checkFromStoreK_sound`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

set_option simprocs false in
theorem accumK_5_1 : accumCornersK 152 2376 5 1 0 7 = encS 152 2376 (SK_5_1.getD 29 default) := by
  unfold accumCornersK buildCornersC
  rw [show List.range (shapeCap 5 + 2) = [0, 1, 2, 3, 4, 5, 6, 7, 8] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    cornersAtK_5_0, cornersAtK_5_1, cornersAtK_5_2, cornersAtK_5_3, cornersAtK_5_4, cornersAtK_5_5, cornersAtK_5_6, cornersAtK_5_7, cornersAtK_5_8, List.append_assoc, List.foldl_append]
  have e0 := blockK_5_1_0
  have e1 := blockK_5_1_1
  have e2 := blockK_5_1_2
  have e3 := blockK_5_1_3
  have e4 := blockK_5_1_4
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.foldl_append] at e0 e1 e2 e3 e4
  rw [e0, e1, e2, e3, e4]
#print axioms accumK_5_1

theorem accK_5_1 : checkFromAcc 5 1 0 7 (finishD 1 0 (SK_5_1.getD 29 default).1) = true := by
  rw [checkFromAcc_eq_groups, show groupList 5 1 0 7 = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (5, 2), (6, 0), (6, 1), (6, 2), (7, 0), (7, 1), (7, 2)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel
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

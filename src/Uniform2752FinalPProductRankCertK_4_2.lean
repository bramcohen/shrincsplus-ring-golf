import Uniform2752FinalPProductRankCertK_4_2_F0
import Uniform2752FinalPProductRankCertK_4_2_F1
import Uniform2752FinalPProductRankCertK_4_2_F2
import Uniform2752FinalPProductRankCertK_4_2_F3
import Uniform2752FinalPProductRankCertK_4_2_F4
import Uniform2752FinalPProductRankCertK_4_2_F5
import Uniform2752FinalPProductRankCertK_4_2_F6
import Uniform2752FinalPProductRankCertK_4_2_F7
import Uniform2752FinalPProductRankCertKStore
import Uniform2752FinalPProductRankCertKCorners4

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): `sliceK_4_2 : checkShapeSlice 4 2 0 6 = true` through the
packed certificate `checkShapeSliceK 152 2592 4 2 0 6` and `checkShapeSliceK_sound`
(`Uniform2752FinalPProductRankCertKSound`). The corner list is cut into 46 runs of corner pieces
(at most 200 corners each; pieces in `Uniform2752FinalPProductRankCertKCorners4`). The packed state after each run is an entry of one of `SK_4_2_0`, `SK_4_2_1`, `SK_4_2_2`
(`Uniform2752FinalPProductRankCertK_4_2_D0`, `Uniform2752FinalPProductRankCertK_4_2_D1`, `Uniform2752FinalPProductRankCertK_4_2_D2`), checked run by run in `Uniform2752FinalPProductRankCertK_4_2_F0`, `Uniform2752FinalPProductRankCertK_4_2_F1`, `Uniform2752FinalPProductRankCertK_4_2_F2`, `Uniform2752FinalPProductRankCertK_4_2_F3`, `Uniform2752FinalPProductRankCertK_4_2_F4`, `Uniform2752FinalPProductRankCertK_4_2_F5`, `Uniform2752FinalPProductRankCertK_4_2_F6`, `Uniform2752FinalPProductRankCertK_4_2_F7`. `checkK_4_2` runs the final check on the stored last state
(`checkFromStoreK`: the bounds `2·lt < 2^152` and `2·ls < 2^2592`, balanced-digit form, then the accumulator
against `sharedEBank`, one goal per group of `groupList`), which implies the packed
final check by `checkFromStoreK_sound`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

set_option simprocs false in
theorem accumK_4_2 : accumCornersK 152 2592 4 2 0 6 = encS 152 2592 (SK_4_2_2.getD 9 default) := by
  unfold accumCornersK buildCornersC
  rw [show List.range (shapeCap 4 + 2) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    cornersAtK_4_0, cornersAtK_4_1, cornersAtK_4_2, cornersAtK_4_3, cornersAtK_4_4, cornersAtK_4_5, cornersAtK_4_6, cornersAtK_4_7, cornersAtK_4_8, cornersAtK_4_9, List.append_assoc, List.foldl_append]
  have e0 := blockK_4_2_0
  have e1 := blockK_4_2_1
  have e2 := blockK_4_2_2
  have e3 := blockK_4_2_3
  have e4 := blockK_4_2_4
  have e5 := blockK_4_2_5
  have e6 := blockK_4_2_6
  have e7 := blockK_4_2_7
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.foldl_append] at e0 e1 e2 e3 e4 e5 e6 e7
  rw [e0, e1, e2, e3, e4, e5, e6, e7]
#print axioms accumK_4_2

theorem accK_4_2 : checkFromAcc 4 2 0 6 (finishD 2 0 (SK_4_2_2.getD 9 default).1) = true := by
  rw [checkFromAcc_eq_groups, show groupList 4 2 0 6 = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (4, 0), (4, 1), (4, 2), (5, 0), (5, 1), (5, 2), (6, 0), (6, 1), (6, 2)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel
#print axioms accK_4_2

theorem checkK_4_2 : checkFromStoreK 152 2592 4 2 0 6 (SK_4_2_2.getD 9 default) = true :=
  checkFromStoreK_of 152 2592 4 2 0 6 _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) accK_4_2
#print axioms checkK_4_2

theorem sliceK_4_2 : checkShapeSlice 4 2 0 6 = true := by
  refine checkShapeSliceK_sound 152 2592 4 2 0 6 ?_
  unfold checkShapeSliceK
  rw [accumK_4_2]
  exact checkFromStoreK_sound 152 2592 4 2 0 6 _ checkK_4_2

#print axioms sliceK_4_2

end Uniform2754.ChainDetailed.Product.RankCert

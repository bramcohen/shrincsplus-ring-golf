import Uniform2752FinalPProductRankCertK_1_4_F0
import Uniform2752FinalPProductRankCertKStore
import Uniform2752FinalPProductRankCertKCorners1

/-! Statement and proofs; built by the lead before landing.

New module (no old counterpart): `sliceK_1_4 : checkShapeSlice 1 4 0 4 = true` through the
packed certificate `checkShapeSliceK 120 2784 1 4 0 4` and `checkShapeSliceK_sound`
(`Uniform2752FinalPProductRankCertKSound`). The corner list is cut into 8 runs of corner pieces
(at most 700 corners each; pieces in `Uniform2752FinalPProductRankCertKCorners1`). The packed state after each run is an entry of `SK_1_4`
(`Uniform2752FinalPProductRankCertK_1_4_D`), checked run by run in `Uniform2752FinalPProductRankCertK_1_4_F0`. `checkK_1_4` runs the final check on the stored last state
(`checkFromStoreK`: the bounds `2·lt < 2^120` and `2·ls < 2^2784`, balanced-digit form, then the accumulator
against `sharedEBank`, one goal per group of `groupList`), which implies the packed
final check by `checkFromStoreK_sound`. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product.RankCert

set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

set_option simprocs false in
theorem accumK_1_4 : accumCornersK 120 2784 1 4 0 4 = encS 120 2784 (SK_1_4.getD 7 default) := by
  unfold accumCornersK buildCornersC
  rw [show List.range (shapeCap 1 + 2) = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    cornersAtK_1_0, cornersAtK_1_1, cornersAtK_1_2, cornersAtK_1_3, cornersAtK_1_4, cornersAtK_1_5, cornersAtK_1_6, cornersAtK_1_7, List.append_assoc, List.foldl_append]
  have e0 := blockK_1_4_0
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.foldl_append] at e0
  rw [e0]
#print axioms accumK_1_4

theorem accK_1_4 : checkFromAcc 1 4 0 4 (finishD 4 0 (SK_1_4.getD 7 default).1) = true := by
  rw [checkFromAcc_eq_groups, show groupList 1 4 0 4 = [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0)] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals decide +kernel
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

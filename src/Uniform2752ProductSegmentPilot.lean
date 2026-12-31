import Uniform2752FinalPProductRankCertK_1_1_D
import Uniform2752FinalPProductRankCertKGroups1
import Uniform2752FinalPProductRankCertKCorners1
import Uniform2752FinalPProductRankCertK_4_2_D0
import Uniform2752FinalPProductRankCertK_4_2_D1
import Uniform2752ProductSegments
import Uniform2752FinalPProductRankCertK_4_1_D
import Uniform2752FinalPProductRankCertKGroups4

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

noncomputable def checkpoint41 : Nat → StK
  | 0 => initK 4 1 0 7
  | i+1 => encS 144 2368 (SK_4_1.getD i default)

theorem segment41 :
    Run (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144)))
      (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7)
      checkpoint41 0 6 [CK_4_0_0, CK_4_0_1, CK_4_0_2, CK_4_0_3, CK_4_1_0, CK_4_1_1] := by
  refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.empty _))))))
  all_goals
    rw [foldl_stepK_eq_groups]
    simp only [cgK_4_0_0, cgK_4_0_1, cgK_4_0_2, cgK_4_0_3, cgK_4_1_0, cgK_4_1_1]
    decide +kernel

#print axioms segment41

theorem pilot11 :
    [CK_1_0_0, CK_1_1_0, CK_1_2_0, CK_1_3_0, CK_1_4_0, CK_1_5_0, CK_1_6_0, CK_1_7_0].flatten.foldl
      (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2120)) (Int.ofNat (2 ^ (16 * 2120))) 1 1 0 7)
      (initK 1 1 0 7) = encS 120 2120 (SK_1_1.getD 7 default) := by
  refine Run.out (fun i => encS 120 2120 (SK_1_1.getD (0+i) default)) 7 ?_
  refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.empty _))))))))
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 1 1 (by decide)]
    simp only [cgK_1_0_0, cgK_1_1_0, cgK_1_2_0, cgK_1_3_0, cgK_1_4_0, cgK_1_5_0, cgK_1_6_0, cgK_1_7_0]
    decide +kernel

#print axioms pilot11

theorem pilot42 :
    [CK_4_4_1, CK_4_4_2, CK_4_4_3, CK_4_4_4, CK_4_5_0, CK_4_5_1].flatten.foldl
      (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2592)) (Int.ofNat (2 ^ (16 * 2592))) 4 2 0 6)
      (encS 152 2592 (SK_4_2_0.getD 17 default)) = encS 152 2592 (SK_4_2_1.getD 5 default) := by
  refine Run.out (fun i => encS 152 2592 (SK_4_2_1.getD (0+i) default)) 5 ?_
  refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.empty _))))))
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 4 2 (by decide)]
    simp only [cgK_4_4_1, cgK_4_4_2, cgK_4_4_3, cgK_4_4_4, cgK_4_5_0, cgK_4_5_1]
    decide +kernel

#print axioms pilot42

set_option simprocs false in
theorem pilotAccum11 : accumCornersK 120 2120 1 1 0 7 = encS 120 2120 (SK_1_1.getD 7 default) := by
  unfold accumCornersK buildCornersC
  rw [show List.range (shapeCap 1 + 2) = [0, 1, 2, 3, 4, 5, 6, 7] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
    cornersAtK_1_0, cornersAtK_1_1, cornersAtK_1_2, cornersAtK_1_3, cornersAtK_1_4, cornersAtK_1_5, cornersAtK_1_6, cornersAtK_1_7, List.append_assoc, List.foldl_append]
  have e0 := pilot11
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.foldl_append] at e0
  rw [e0]
#print axioms pilotAccum11
end Uniform2754.ChainDetailed.Product.RankCert

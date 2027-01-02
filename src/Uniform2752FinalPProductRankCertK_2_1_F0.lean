import Uniform2752FinalPProductRankCertK_2_1_D
import Uniform2752FinalPProductRankCertKGroups2
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem blockK_2_1_0 :
    [CK_2_0_0, CK_2_1_0, CK_2_2_0, CK_2_3_0, CK_2_4_0, CK_2_5_0, CK_2_6_0, CK_2_7_0].flatten.foldl
      (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2120)) (Int.ofNat (2 ^ (16 * 2120))) 2 1 0 7)
      (initK 2 1 0 7) = encS 120 2120 (SK_2_1.getD 7 default) := by
  refine Run.out (fun i => encS 120 2120 (SK_2_1.getD (0+i) default)) 7 ?_
  refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.empty _))))))))
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 2 1 (by decide)]
    simp only [cgK_2_0_0, cgK_2_1_0, cgK_2_2_0, cgK_2_3_0, cgK_2_4_0, cgK_2_5_0, cgK_2_6_0, cgK_2_7_0]
    decide +kernel

#print axioms blockK_2_1_0
end Uniform2754.ChainDetailed.Product.RankCert

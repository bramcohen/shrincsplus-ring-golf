import Uniform2752FinalPProductRankCertK_1_3_D
import Uniform2752FinalPProductRankCertKGroups1
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem blockK_1_3_0 :
    [CK_1_0_0, CK_1_1_0, CK_1_2_0, CK_1_3_0, CK_1_4_0, CK_1_5_0, CK_1_6_0, CK_1_7_0].flatten.foldl
      (stepK (Int.ofNat (2 ^ 120)) (Int.ofNat (2 ^ (16 * 120))) (Int.ofNat (2 ^ 2560)) (Int.ofNat (2 ^ (16 * 2560))) 1 3 0 5)
      (initK 1 3 0 5) = encS 120 2560 (SK_1_3.getD 7 default) := by
  refine Run.out (fun i => encS 120 2560 (SK_1_3.getD (0+i) default)) 7 ?_
  refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.empty _))))))))
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 1 3 (by decide)]
    simp only [cgK_1_0_0, cgK_1_1_0, cgK_1_2_0, cgK_1_3_0, cgK_1_4_0, cgK_1_5_0, cgK_1_6_0, cgK_1_7_0]
    decide +kernel

#print axioms blockK_1_3_0
end Uniform2754.ChainDetailed.Product.RankCert

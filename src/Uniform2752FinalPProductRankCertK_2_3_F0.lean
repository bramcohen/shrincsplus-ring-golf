import Uniform2752FinalPProductRankCertK_2_3_D
import Uniform2752FinalPProductRankCertKGroups2
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem blockK_2_3_0 :
    [CK_2_0_0, CK_2_1_0, CK_2_2_0, CK_2_3_0, CK_2_4_0, CK_2_5_0, CK_2_6_0, CK_2_7_0].flatten.foldl
      (stepK (Int.ofNat (2 ^ 128)) (Int.ofNat (2 ^ (16 * 128))) (Int.ofNat (2 ^ 2568)) (Int.ofNat (2 ^ (16 * 2568))) 2 3 0 5)
      (initK 2 3 0 5) = encS 128 2568 (SK_2_3.getD 7 default) := by
  refine Run.out (fun i => encS 128 2568 (SK_2_3.getD (0+i) default)) 7 ?_
  refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.empty _))))))))
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 2 3 (by decide)]
    simp only [cgK_2_0_0, cgK_2_1_0, cgK_2_2_0, cgK_2_3_0, cgK_2_4_0, cgK_2_5_0, cgK_2_6_0, cgK_2_7_0]
    decide +kernel

#print axioms blockK_2_3_0
end Uniform2754.ChainDetailed.Product.RankCert

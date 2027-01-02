import Uniform2752FinalPProductRankCertK_5_3_D
import Uniform2752FinalPProductRankCertKGroups5
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem blockK_5_3_0 :
    [CK_5_0_0, CK_5_0_1, CK_5_1_0, CK_5_1_1, CK_5_1_2, CK_5_2_0].flatten.foldl
      (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 5 3 0 5)
      (initK 5 3 0 5) = encS 152 2824 (SK_5_3.getD 5 default) := by
  refine Run.out (fun i => encS 152 2824 (SK_5_3.getD (0+i) default)) 5 ?_
  refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.empty _))))))
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 5 3 (by decide)]
    simp only [cgK_5_0_0, cgK_5_0_1, cgK_5_1_0, cgK_5_1_1, cgK_5_1_2, cgK_5_2_0]
    decide +kernel

#print axioms blockK_5_3_0
end Uniform2754.ChainDetailed.Product.RankCert

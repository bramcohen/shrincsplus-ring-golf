import Uniform2752FinalPProductRankCertK_4_3_D1
import Uniform2752FinalPProductRankCertKGroups4
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem blockK_4_3_4 :
    [CK_4_5_2, CK_4_5_3, CK_4_5_4, CK_4_6_0, CK_4_6_1, CK_4_6_2].flatten.foldl
      (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5)
      (encS 152 2824 (SK_4_3_1.getD 5 default)) = encS 152 2824 (SK_4_3_1.getD 11 default) := by
  refine Run.out (fun i => encS 152 2824 (SK_4_3_1.getD (6+i) default)) 5 ?_
  refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.empty _))))))
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide)]
    simp only [cgK_4_5_2, cgK_4_5_3, cgK_4_5_4, cgK_4_6_0, cgK_4_6_1, cgK_4_6_2]
    decide +kernel

#print axioms blockK_4_3_4
end Uniform2754.ChainDetailed.Product.RankCert

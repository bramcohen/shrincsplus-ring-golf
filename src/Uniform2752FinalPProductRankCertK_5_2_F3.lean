import Uniform2752FinalPProductRankCertK_5_2_D
import Uniform2752FinalPProductRankCertKGroups5
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem blockK_5_2_3 :
    [CK_5_6_0, CK_5_6_1, CK_5_6_2, CK_5_6_3, CK_5_7_0, CK_5_7_1].flatten.foldl
      (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2600)) (Int.ofNat (2 ^ (16 * 2600))) 5 2 0 6)
      (encS 152 2600 (SK_5_2.getD 17 default)) = encS 152 2600 (SK_5_2.getD 23 default) := by
  refine Run.out (fun i => encS 152 2600 (SK_5_2.getD (18+i) default)) 5 ?_
  refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.empty _))))))
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 5 2 (by decide)]
    simp only [cgK_5_6_0, cgK_5_6_1, cgK_5_6_2, cgK_5_6_3, cgK_5_7_0, cgK_5_7_1]
    decide +kernel

#print axioms blockK_5_2_3
end Uniform2754.ChainDetailed.Product.RankCert

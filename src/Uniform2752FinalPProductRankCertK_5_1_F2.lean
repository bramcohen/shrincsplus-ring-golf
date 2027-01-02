import Uniform2752FinalPProductRankCertK_5_1_D
import Uniform2752FinalPProductRankCertKGroups5
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem blockK_5_1_2 :
    [CK_5_4_1, CK_5_4_2, CK_5_5_0, CK_5_5_1, CK_5_5_2, CK_5_5_3].flatten.foldl
      (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2376)) (Int.ofNat (2 ^ (16 * 2376))) 5 1 0 7)
      (encS 152 2376 (SK_5_1.getD 11 default)) = encS 152 2376 (SK_5_1.getD 17 default) := by
  refine Run.out (fun i => encS 152 2376 (SK_5_1.getD (12+i) default)) 5 ?_
  refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.empty _))))))
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 5 1 (by decide)]
    simp only [cgK_5_4_1, cgK_5_4_2, cgK_5_5_0, cgK_5_5_1, cgK_5_5_2, cgK_5_5_3]
    decide +kernel

#print axioms blockK_5_1_2
end Uniform2754.ChainDetailed.Product.RankCert

import Uniform2752FinalPProductRankCertK_4_4_D1
import Uniform2752FinalPProductRankCertKGroups4
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem blockK_4_4_4 :
    [CK_4_5_2, CK_4_5_3, CK_4_5_4, CK_4_6_0, CK_4_6_1, CK_4_6_2].flatten.foldl
      (runStep 152 3048 4 4 4)
      (encS 152 3048 (SK_4_4_1.getD 5 default)) = encS 152 3048 (SK_4_4_1.getD 11 default) := by
  unfold runStep
  refine Run.packed 6 5 ?_
  iterate 6 (refine Run.cons ?_ ?_; rotate_left)
  exact Run.empty _
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide)]
    simp only [cgK_4_5_2, cgK_4_5_3, cgK_4_5_4, cgK_4_6_0, cgK_4_6_1, cgK_4_6_2]
    decide +kernel

end Uniform2754.ChainDetailed.Product.RankCert

import Uniform2752FinalPProductRankCertK_4_3_D0
import Uniform2752FinalPProductRankCertK_4_3_D1
import Uniform2752FinalPProductRankCertKGroups4
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem blockK_4_3_3 :
    [CK_4_4_1, CK_4_4_2, CK_4_4_3, CK_4_4_4, CK_4_5_0, CK_4_5_1].flatten.foldl
      (runStep 152 2824 4 3 5)
      (encS 152 2824 (SK_4_3_0.getD 17 default)) = encS 152 2824 (SK_4_3_1.getD 5 default) := by
  unfold runStep
  refine Run.packed 0 5 ?_
  iterate 6 (refine Run.cons ?_ ?_; rotate_left)
  exact Run.empty _
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide)]
    simp only [cgK_4_4_1, cgK_4_4_2, cgK_4_4_3, cgK_4_4_4, cgK_4_5_0, cgK_4_5_1]
    decide +kernel

end Uniform2754.ChainDetailed.Product.RankCert

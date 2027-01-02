import Uniform2752FinalPProductRankCertK_4_4_D1
import Uniform2752FinalPProductRankCertKGroups4
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem blockK_4_4_5 :
    [CK_4_6_3, CK_4_6_4, CK_4_7_0, CK_4_7_1, CK_4_7_2, CK_4_7_3].flatten.foldl
      (runStep 152 3048 4 4 4)
      (encS 152 3048 (SK_4_4_1.getD 11 default)) = encS 152 3048 (SK_4_4_1.getD 17 default) := by
  unfold runStep
  refine Run.packed 12 5 ?_
  iterate 6 (refine Run.cons ?_ ?_; rotate_left)
  exact Run.empty _
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide)]
    simp only [cgK_4_6_3, cgK_4_6_4, cgK_4_7_0, cgK_4_7_1, cgK_4_7_2, cgK_4_7_3]
    decide +kernel

end Uniform2754.ChainDetailed.Product.RankCert

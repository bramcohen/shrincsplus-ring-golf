import Uniform2752FinalPProductRankCertK_5_4_D1
import Uniform2752FinalPProductRankCertKGroups5
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

theorem blockK_5_4_4 :
    [CK_5_7_2, CK_5_7_3, CK_5_8_0, CK_5_8_1, CK_5_8_2, CK_5_8_3].flatten.foldl
      (runStep 160 3048 5 4 4)
      (encS 160 3048 (SK_5_4_1.getD 5 default)) = encS 160 3048 (SK_5_4_1.getD 11 default) := by
  unfold runStep
  refine Run.packed 6 5 ?_
  iterate 6 (refine Run.cons ?_ ?_; rotate_left)
  exact Run.empty _
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 5 4 (by decide)]
    simp only [cgK_5_7_2, cgK_5_7_3, cgK_5_8_0, cgK_5_8_1, cgK_5_8_2, cgK_5_8_3]
    decide +kernel

end Uniform2754.ChainDetailed.Product.RankCert

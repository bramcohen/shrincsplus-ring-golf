import Uniform2752FinalPProductRankCertK_4_3_D2
import Uniform2752FinalPProductRankCertKGroups4
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem blockK_4_3_7 :
    [CK_4_9_1, CK_4_9_2, CK_4_9_3, CK_4_9_4].flatten.foldl
      (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 2824)) (Int.ofNat (2 ^ (16 * 2824))) 4 3 0 5)
      (encS 152 2824 (SK_4_3_2.getD 5 default)) = encS 152 2824 (SK_4_3_2.getD 9 default) := by
  refine Run.out (fun i => encS 152 2824 (SK_4_3_2.getD (6+i) default)) 3 ?_
  refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.empty _))))
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 4 3 (by decide)]
    simp only [cgK_4_9_1, cgK_4_9_2, cgK_4_9_3, cgK_4_9_4]
    decide +kernel

#print axioms blockK_4_3_7
end Uniform2754.ChainDetailed.Product.RankCert

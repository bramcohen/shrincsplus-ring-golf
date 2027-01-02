import Uniform2752FinalPProductRankCertK_4_4_D0
import Uniform2752FinalPProductRankCertKGroups4
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem blockK_4_4_2 :
    [CK_4_3_0, CK_4_3_1, CK_4_3_2, CK_4_3_3, CK_4_3_4, CK_4_4_0].flatten.foldl
      (stepK (Int.ofNat (2 ^ 152)) (Int.ofNat (2 ^ (16 * 152))) (Int.ofNat (2 ^ 3048)) (Int.ofNat (2 ^ (16 * 3048))) 4 4 0 4)
      (encS 152 3048 (SK_4_4_0.getD 11 default)) = encS 152 3048 (SK_4_4_0.getD 17 default) := by
  refine Run.out (fun i => encS 152 3048 (SK_4_4_0.getD (12+i) default)) 5 ?_
  refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.empty _))))))
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 4 4 (by decide)]
    simp only [cgK_4_3_0, cgK_4_3_1, cgK_4_3_2, cgK_4_3_3, cgK_4_3_4, cgK_4_4_0]
    decide +kernel

#print axioms blockK_4_4_2
end Uniform2754.ChainDetailed.Product.RankCert

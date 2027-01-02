import Uniform2752FinalPProductRankCertK_4_1_D
import Uniform2752FinalPProductRankCertKGroups4
import Uniform2752ProductSegments

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000000
set_option maxRecDepth 64000

theorem blockK_4_1_6 :
    [CK_4_7_4, CK_4_8_0, CK_4_8_1, CK_4_8_2, CK_4_8_3, CK_4_9_0].flatten.foldl
      (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144))) (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7)
      (encS 144 2368 (SK_4_1.getD 35 default)) = encS 144 2368 (SK_4_1.getD 41 default) := by
  refine Run.out (fun i => encS 144 2368 (SK_4_1.getD (36+i) default)) 5 ?_
  refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.empty _))))))
  all_goals
    rw [foldl_stepK_eq_groups, withGroups_pos 4 1 (by decide)]
    simp only [cgK_4_7_4, cgK_4_8_0, cgK_4_8_1, cgK_4_8_2, cgK_4_8_3, cgK_4_9_0]
    decide +kernel

#print axioms blockK_4_1_6
end Uniform2754.ChainDetailed.Product.RankCert

import Uniform2752ProductSegments
import Uniform2752FinalPProductRankCertK_4_1_D
import Uniform2752FinalPProductRankCertKGroups4

namespace Uniform2754.ChainDetailed.Product.RankCert
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 64000

noncomputable def checkpoint41 : Nat → StK
  | 0 => initK 4 1 0 7
  | i+1 => encS 144 2368 (SK_4_1.getD i default)

theorem segment41 :
    Run (stepK (Int.ofNat (2 ^ 144)) (Int.ofNat (2 ^ (16 * 144)))
      (Int.ofNat (2 ^ 2368)) (Int.ofNat (2 ^ (16 * 2368))) 4 1 0 7)
      checkpoint41 0 6 [CK_4_0_0, CK_4_0_1, CK_4_0_2, CK_4_0_3, CK_4_1_0, CK_4_1_1] := by
  refine Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.cons ?_ (Run.empty _))))))
  all_goals
    rw [foldl_stepK_eq_groups]
    simp only [cgK_4_0_0, cgK_4_0_1, cgK_4_0_2, cgK_4_0_3, cgK_4_1_0, cgK_4_1_1]
    decide +kernel

#print axioms segment41
end Uniform2754.ChainDetailed.Product.RankCert

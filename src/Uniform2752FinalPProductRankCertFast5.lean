import Uniform2752FinalPProductRankCertFastCore

/-! Single-declaration `RankCertFast` certificate for shape `sh = 5` (`m ∈ 0..4`). -/
namespace Uniform2754.ChainDetailed.Product.RankCert.Fast

set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 500000000
set_option exponentiation.threshold 2000000

theorem shapeFast_5_ok : checkShapeAllFast 5 = true := by
  decide +kernel

#print axioms shapeFast_5_ok

end Uniform2754.ChainDetailed.Product.RankCert.Fast

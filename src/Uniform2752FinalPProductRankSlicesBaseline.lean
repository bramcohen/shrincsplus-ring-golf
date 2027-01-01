import Uniform2752FinalPProductRankSlicesAll

/-! Baseline wrapper for head-to-head timing comparison against
`Uniform2752FinalPProductRankSlicesFast` (Cut `C8`). -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product

theorem RankCert.fullSlicesHoldBaseline : RankCert.FullSlicesHold :=
  RankCert.fullSlicesHold

#print axioms RankCert.fullSlicesHoldBaseline

end Uniform2754.ChainDetailed.Product

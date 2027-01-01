import Uniform2752FinalPProductRankSlicesFast

set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product

open Uniform2754.ChainDetailed.Product.SharedEBank

theorem RankCert.fullSlicesHold : RankCert.FullSlicesHold :=
  RankCert.fullSlicesHoldFast

/-- The rank-step input, discharged by the 5 fast single-shape certificates. -/
instance rankStepHoldsNarrow_fact : Fact (RankStepHoldsNarrow sharedEBank) :=
  rankStepHoldsNarrow_fact_fast

#print axioms RankCert.fullSlicesHold

end Uniform2754.ChainDetailed.Product

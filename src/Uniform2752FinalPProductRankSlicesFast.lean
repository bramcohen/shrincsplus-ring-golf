import Uniform2752FinalPProductRankCertFastProof
import Uniform2752FinalPProductRankCertFast0
import Uniform2752FinalPProductRankCertFast1
import Uniform2752FinalPProductRankCertFast2
import Uniform2752FinalPProductRankCertFast4
import Uniform2752FinalPProductRankCertFast5
import Uniform2752FinalPProductRankBridge10

/-! Fast 45-slot unpacked rank-slice assembly (`RankCertFast2752`, Cut `C8`).
Proves `RankCert.fullSlicesHoldFast : RankCert.FullSlicesHold` and
`rankStepHoldsNarrow_fact_fast : Fact (RankStepHoldsNarrow sharedEBank)`
from the 5 single-shape kernel checks `shapeFast_{0,1,2,4,5}_ok` with zero
imports of the 145 `RankCertK*` baseline modules. -/
set_option autoImplicit false

namespace Uniform2754.ChainDetailed.Product

open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.RankCert.Fast

theorem RankCert.fullSlicesHoldFast : RankCert.FullSlicesHold := by
  have h0 := checkShapeAllFast_sound (Or.inl rfl) shapeFast_0_ok
  have h1 := checkShapeAllFast_sound (Or.inr (Or.inl rfl)) shapeFast_1_ok
  have h2 := checkShapeAllFast_sound (Or.inr (Or.inr (Or.inl rfl))) shapeFast_2_ok
  have h4 := checkShapeAllFast_sound (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) shapeFast_4_ok
  have h5 := checkShapeAllFast_sound (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) shapeFast_5_ok
  intro q hq
  unfold RankCert.fullSlices at hq
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h0 0 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h1 0 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h1 1 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h1 2 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h1 3 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h1 4 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h2 0 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h2 1 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h2 2 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h2 3 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h2 4 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h4 0 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h4 1 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h4 2 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h4 3 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h4 4 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h5 0 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h5 1 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h5 2 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h5 3 (by decide)
  rcases List.mem_cons.mp hq with rfl | hq
  · exact h5 4 (by decide)
  exact (List.not_mem_nil hq).elim

/-- The rank-step input, discharged by the 5 fast single-shape certificates. -/
theorem rankStepHoldsNarrow_fact_fast : Fact (RankStepHoldsNarrow sharedEBank) :=
  ⟨rankStepHoldsNarrow_of_slices RankCert.fullSlicesHoldFast⟩

#print axioms RankCert.fullSlicesHoldFast
#print axioms rankStepHoldsNarrow_fact_fast

end Uniform2754.ChainDetailed.Product

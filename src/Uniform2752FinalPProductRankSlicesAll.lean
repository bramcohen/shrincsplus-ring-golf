import Uniform2752FinalPProductRankCertK_0_0
import Uniform2752FinalPProductRankCertK_1_0
import Uniform2752FinalPProductRankCertK_1_1
import Uniform2752FinalPProductRankCertK_1_2
import Uniform2752FinalPProductRankCertK_1_3
import Uniform2752FinalPProductRankCertK_1_4
import Uniform2752FinalPProductRankCertK_2_0
import Uniform2752FinalPProductRankCertK_2_1
import Uniform2752FinalPProductRankCertK_2_2
import Uniform2752FinalPProductRankCertK_2_3
import Uniform2752FinalPProductRankCertK_2_4
import Uniform2752FinalPProductRankCertK_4_0
import Uniform2752FinalPProductRankCertK_4_1
import Uniform2752FinalPProductRankCertK_4_2
import Uniform2752FinalPProductRankCertK_4_3
import Uniform2752FinalPProductRankCertK_4_4
import Uniform2752FinalPProductRankCertK_5_0
import Uniform2752FinalPProductRankCertK_5_1
import Uniform2752FinalPProductRankCertK_5_2
import Uniform2752FinalPProductRankCertK_5_3
import Uniform2752FinalPProductRankCertK_5_4
import Uniform2752FinalPProductRankBridge10
import Alias29Balance
import Mathlib
import Uniform2754PairedHighTileKernel
import Alias29JoinedPrices
import Uniform2754Margin
import Alias29CommonWidth
import Alias29FastTerminalEq
import Alias29PairedShareEq
import Alias29ContactsPairTapeCompose
import Alias29ContactsPairTapeProof
import Alias29ContactsPairTapeQuickEq
import Alias29ContactsPairRegistry
import Alias29ContactsPairTapeColumn
import Alias29FastTerminal
import Uniform2752LocalFourHM1Joint
import Uniform2752FinalPProductRootCostV5N
set_option autoImplicit false
namespace Uniform2754.ChainDetailed.Product
open Uniform2754.ChainDetailed.Product.SharedEBank
theorem RankCert.fullSlicesHold : RankCert.FullSlicesHold := by
 intro q hq
 unfold RankCert.fullSlices at hq
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_0_0
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_1_0
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_1_1
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_1_2
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_1_3
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_1_4
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_2_0
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_2_1
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_2_2
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_2_3
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_2_4
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_4_0
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_4_1
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_4_2
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_4_3
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_4_4
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_5_0
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_5_1
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_5_2
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_5_3
 rcases List.mem_cons.mp hq with rfl | hq
 · exact RankCert.sliceK_5_4
 exact (List.not_mem_nil hq).elim
instance rankStepHoldsNarrow_fact : Fact (RankStepHoldsNarrow sharedEBank) :=
 ⟨rankStepHoldsNarrow_of_slices RankCert.fullSlicesHold⟩
#print axioms RankCert.fullSlicesHold
end Uniform2754.ChainDetailed.Product
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
namespace SecurityInputsNarrow
end SecurityInputsNarrow
end
end Short2755.Primary.RootGame.Alias29.Reentry

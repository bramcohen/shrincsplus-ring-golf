import Uniform2754ChainFootprintRoll
import Uniform2754ChainPrefixProofSimple4U16
import Uniform2754ChainPrefixProofIndexFlow

/-! Two checks from existing boundary pages. The imports supply prices
    at the boundary, switches, decks and the expected scalar. The proof
    terms do not use the intermediate indexed pages or their audits. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Simple4U16
noncomputable section
set_option maxRecDepth 64000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 20000000
set_option Elab.async false
theorem roll4 : opening 16 4 (Roll.run 16 4 6 useDeck cut 7 12 (readRows v7) 7) = some result := by decide +kernel
#print axioms roll4
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Simple4U16

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Test6
noncomputable section
set_option maxRecDepth 64000
set_option maxHeartbeats 600000000
set_option exponentiation.threshold 20000000
set_option Elab.async false
theorem roll6 : opening 16 6 (Roll.run 16 6 6 table2 cuts2 3 12 (readRows v3) 3) = some amount := by decide +kernel
#print axioms roll6
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Index.Test6

import Uniform2754ChainWarmProofTraceFlat
import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice32B1Q28
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
def vs : List Nat := eval% Proposal.estimateFlat 32 1 28
def sheet : Sheet := flatSheet vs
theorem bounds : layerOK (init book32_1_0 book32_1_2) 28 sheet :=
  flatLayer a32 b32 28 vs rfl (by decide +kernel)
#print axioms bounds

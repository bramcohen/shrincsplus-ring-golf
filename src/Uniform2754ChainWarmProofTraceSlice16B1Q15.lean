import Uniform2754ChainWarmProofTraceFlat
import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B1Q15
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
def vs : List Nat := eval% Proposal.estimateFlat 16 1 15
def sheet : Sheet := flatSheet vs
theorem bounds : layerOK (init book16_1_0 book16_1_2) 15 sheet :=
  flatLayer a16 b16 15 vs rfl (by decide +kernel)
#print axioms bounds

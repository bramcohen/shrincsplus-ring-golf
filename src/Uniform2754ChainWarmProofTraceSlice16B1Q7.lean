import Uniform2754ChainWarmProofTraceFlat
import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B1Q7
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
def vs : List Nat := eval% Proposal.estimateFlat 16 1 7
def sheet : Sheet := flatSheet vs
theorem bounds : layerOK (init book16_1_0 book16_1_2) 7 sheet :=
  flatLayer a16 b16 7 vs rfl (by decide +kernel)
#print axioms bounds

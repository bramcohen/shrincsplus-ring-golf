import Uniform2754ChainWarmProofTraceFlat
import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice32B1Q25
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
private def r := eval% Proposal.estimateFlat 32 1 25
def sheet := flatSheet r
theorem bounds : layerOK (init book32_1_0 book32_1_2) 25 sheet := flatLayerOK a32 b32 25 r

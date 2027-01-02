import Uniform2754ChainWarmProofTraceFlat
import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B1Q20
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
private def r := eval% Proposal.estimateFlat 16 1 20
def sheet := flatSheet r
theorem bounds : layerOK (init book16_1_0 book16_1_2) 20 sheet := flatLayerOK a16 b16 20 r

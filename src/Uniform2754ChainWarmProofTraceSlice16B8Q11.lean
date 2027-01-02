import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B8Q11
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
private def r := eval% Proposal.estimateRows 16 8 11
def sheet := rowSheet r
theorem bounds : layerOK c8 11 sheet := rowsLayerOK c8 11 r

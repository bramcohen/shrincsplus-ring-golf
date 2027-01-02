import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B7Q21
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
private def r := eval% Proposal.estimateRows 16 7 21
def sheet := rowSheet r
theorem bounds : layerOK c7 21 sheet := rowsLayerOK c7 21 r

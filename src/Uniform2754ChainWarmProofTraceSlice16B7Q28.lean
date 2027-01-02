import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B7Q28
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
private def r := eval% Proposal.estimateRows 16 7 28
def sheet := rowSheet r
theorem bounds : layerOK c7 28 sheet := rowsLayerOK c7 28 r

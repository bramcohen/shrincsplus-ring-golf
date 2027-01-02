import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B7Q22
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
private def r := eval% Proposal.estimateRows 16 7 22
def sheet := rowSheet r
theorem bounds : layerOK c7 22 sheet := rowsLayerOK c7 22 r

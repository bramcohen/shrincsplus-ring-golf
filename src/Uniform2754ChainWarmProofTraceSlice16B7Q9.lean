import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B7Q9
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
private def r := eval% Proposal.estimateRows 16 7 9
def sheet := rowSheet r
theorem bounds : layerOK c7 9 sheet := rowsLayerOK c7 9 r

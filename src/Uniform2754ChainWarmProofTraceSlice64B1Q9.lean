import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice64B1Q9
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
private def r := eval% Proposal.estimateRows 64 1 9
def sheet := rowSheet r
theorem bounds : layerOK c64 9 sheet := rowsLayerOK c64 9 r

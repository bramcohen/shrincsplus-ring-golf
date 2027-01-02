import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B8Q9
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
def rows : List (List Nat) := eval% Proposal.estimateRows 16 8 9
def sheet : Sheet := rowSheet rows
theorem bounds : layerOK (last book16_8_1) 9 sheet :=
  rowsLayer (last book16_8_1) 9 rows rfl (by decide +kernel)
#print axioms bounds

import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B7Q19
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
def rows : List (List Nat) := eval% Proposal.estimateRows 16 7 19
def sheet : Sheet := rowSheet rows
theorem bounds : layerOK (check book16_7_0 book16_7_2) 19 sheet :=
  rowsLayer (check book16_7_0 book16_7_2) 19 rows rfl (by decide +kernel)
#print axioms bounds

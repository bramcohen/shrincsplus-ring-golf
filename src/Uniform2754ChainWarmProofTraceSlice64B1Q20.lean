import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice64B1Q20
set_option maxHeartbeats 20000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768
def rows : List (List Nat) := eval% Proposal.estimateRows 64 1 20
def sheet : Sheet := rowSheet rows
theorem bounds : layerOK (init book64_1_0 book64_1_2) 20 sheet :=
  rowsLayer (init book64_1_0 book64_1_2) 20 rows rfl (by decide +kernel)
#print axioms bounds

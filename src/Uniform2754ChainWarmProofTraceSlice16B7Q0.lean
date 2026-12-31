import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B7Q0
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768

def family := check book16_7_0 book16_7_2
def r0 : Row := WarmCore.Proposal.fromList (eval% ((List.range (0+1)).map (WarmCore.Proposal.estimate 16 7 0 0)))
theorem p0 : rowOK family 0 0 r0 = true := by decide +kernel
def sheet : Sheet := (put 0 r0 (fun _ _ => 0))
theorem bounds : layerOK (check book16_7_0 book16_7_2) 0 sheet := by
  unfold layerOK sheet
  exact (addOK p0 (nilOK _ _))
#print axioms bounds

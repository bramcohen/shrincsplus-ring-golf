import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B8Q2
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768

def family := last book16_8_1
def r0 : Row := WarmCore.Proposal.fromList (eval% ((List.range (0+1)).map (WarmCore.Proposal.estimate 16 8 2 0)))
theorem p0 : rowOK family 2 0 r0 = true := by decide +kernel
def r1 : Row := WarmCore.Proposal.fromList (eval% ((List.range (1+1)).map (WarmCore.Proposal.estimate 16 8 2 1)))
theorem p1 : rowOK family 2 1 r1 = true := by decide +kernel
def r2 : Row := WarmCore.Proposal.fromList (eval% ((List.range (2+1)).map (WarmCore.Proposal.estimate 16 8 2 2)))
theorem p2 : rowOK family 2 2 r2 = true := by decide +kernel
def sheet : Sheet := (put 2 r2 (put 1 r1 (put 0 r0 (fun _ _ => 0))))
theorem bounds : layerOK (last book16_8_1) 2 sheet := by
  unfold layerOK sheet
  exact (addOK p2 (addOK p1 (addOK p0 (nilOK _ _))))
#print axioms bounds

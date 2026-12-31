import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B7Q4
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768

def family := check book16_7_0 book16_7_2
def r0 : Row := WarmCore.Proposal.fromList (eval% ((List.range (0+1)).map (WarmCore.Proposal.estimate 16 7 4 0)))
theorem p0 : rowOK family 4 0 r0 = true := by decide +kernel
def r1 : Row := WarmCore.Proposal.fromList (eval% ((List.range (1+1)).map (WarmCore.Proposal.estimate 16 7 4 1)))
theorem p1 : rowOK family 4 1 r1 = true := by decide +kernel
def r2 : Row := WarmCore.Proposal.fromList (eval% ((List.range (2+1)).map (WarmCore.Proposal.estimate 16 7 4 2)))
theorem p2 : rowOK family 4 2 r2 = true := by decide +kernel
def r3 : Row := WarmCore.Proposal.fromList (eval% ((List.range (3+1)).map (WarmCore.Proposal.estimate 16 7 4 3)))
theorem p3 : rowOK family 4 3 r3 = true := by decide +kernel
def r4 : Row := WarmCore.Proposal.fromList (eval% ((List.range (4+1)).map (WarmCore.Proposal.estimate 16 7 4 4)))
theorem p4 : rowOK family 4 4 r4 = true := by decide +kernel
def sheet : Sheet := (put 4 r4 (put 3 r3 (put 2 r2 (put 1 r1 (put 0 r0 (fun _ _ => 0))))))
theorem bounds : layerOK (check book16_7_0 book16_7_2) 4 sheet := by
  unfold layerOK sheet
  exact (addOK p4 (addOK p3 (addOK p2 (addOK p1 (addOK p0 (nilOK _ _))))))
#print axioms bounds

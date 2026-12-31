import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B7Q11
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768

def family := check book16_7_0 book16_7_2
def r0 : Row := WarmCore.Proposal.fromList (eval% ((List.range (0+1)).map (WarmCore.Proposal.estimate 16 7 11 0)))
theorem p0 : rowOK family 11 0 r0 = true := by decide +kernel
def r1 : Row := WarmCore.Proposal.fromList (eval% ((List.range (1+1)).map (WarmCore.Proposal.estimate 16 7 11 1)))
theorem p1 : rowOK family 11 1 r1 = true := by decide +kernel
def r2 : Row := WarmCore.Proposal.fromList (eval% ((List.range (2+1)).map (WarmCore.Proposal.estimate 16 7 11 2)))
theorem p2 : rowOK family 11 2 r2 = true := by decide +kernel
def r3 : Row := WarmCore.Proposal.fromList (eval% ((List.range (3+1)).map (WarmCore.Proposal.estimate 16 7 11 3)))
theorem p3 : rowOK family 11 3 r3 = true := by decide +kernel
def r4 : Row := WarmCore.Proposal.fromList (eval% ((List.range (4+1)).map (WarmCore.Proposal.estimate 16 7 11 4)))
theorem p4 : rowOK family 11 4 r4 = true := by decide +kernel
def r5 : Row := WarmCore.Proposal.fromList (eval% ((List.range (5+1)).map (WarmCore.Proposal.estimate 16 7 11 5)))
theorem p5 : rowOK family 11 5 r5 = true := by decide +kernel
def r6 : Row := WarmCore.Proposal.fromList (eval% ((List.range (6+1)).map (WarmCore.Proposal.estimate 16 7 11 6)))
theorem p6 : rowOK family 11 6 r6 = true := by decide +kernel
def r7 : Row := WarmCore.Proposal.fromList (eval% ((List.range (7+1)).map (WarmCore.Proposal.estimate 16 7 11 7)))
theorem p7 : rowOK family 11 7 r7 = true := by decide +kernel
def r8 : Row := WarmCore.Proposal.fromList (eval% ((List.range (8+1)).map (WarmCore.Proposal.estimate 16 7 11 8)))
theorem p8 : rowOK family 11 8 r8 = true := by decide +kernel
def r9 : Row := WarmCore.Proposal.fromList (eval% ((List.range (9+1)).map (WarmCore.Proposal.estimate 16 7 11 9)))
theorem p9 : rowOK family 11 9 r9 = true := by decide +kernel
def r10 : Row := WarmCore.Proposal.fromList (eval% ((List.range (10+1)).map (WarmCore.Proposal.estimate 16 7 11 10)))
theorem p10 : rowOK family 11 10 r10 = true := by decide +kernel
def r11 : Row := WarmCore.Proposal.fromList (eval% ((List.range (11+1)).map (WarmCore.Proposal.estimate 16 7 11 11)))
theorem p11 : rowOK family 11 11 r11 = true := by decide +kernel
def sheet : Sheet := (put 11 r11 (put 10 r10 (put 9 r9 (put 8 r8 (put 7 r7 (put 6 r6 (put 5 r5 (put 4 r4 (put 3 r3 (put 2 r2 (put 1 r1 (put 0 r0 (fun _ _ => 0)))))))))))))
theorem bounds : layerOK (check book16_7_0 book16_7_2) 11 sheet := by
  unfold layerOK sheet
  exact (addOK p11 (addOK p10 (addOK p9 (addOK p8 (addOK p7 (addOK p6 (addOK p5 (addOK p4 (addOK p3 (addOK p2 (addOK p1 (addOK p0 (nilOK _ _)))))))))))))
#print axioms bounds

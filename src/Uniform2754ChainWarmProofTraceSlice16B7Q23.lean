import Uniform2754ChainWarmProofTraceQuote
namespace WarmCore.Slice16B7Q23
set_option maxHeartbeats 100000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 32768

def family := check book16_7_0 book16_7_2
def r0 : Row := WarmCore.Proposal.fromList (eval% ((List.range (0+1)).map (WarmCore.Proposal.estimate 16 7 23 0)))
theorem p0 : rowOK family 23 0 r0 = true := by decide +kernel
def r1 : Row := WarmCore.Proposal.fromList (eval% ((List.range (1+1)).map (WarmCore.Proposal.estimate 16 7 23 1)))
theorem p1 : rowOK family 23 1 r1 = true := by decide +kernel
def r2 : Row := WarmCore.Proposal.fromList (eval% ((List.range (2+1)).map (WarmCore.Proposal.estimate 16 7 23 2)))
theorem p2 : rowOK family 23 2 r2 = true := by decide +kernel
def r3 : Row := WarmCore.Proposal.fromList (eval% ((List.range (3+1)).map (WarmCore.Proposal.estimate 16 7 23 3)))
theorem p3 : rowOK family 23 3 r3 = true := by decide +kernel
def r4 : Row := WarmCore.Proposal.fromList (eval% ((List.range (4+1)).map (WarmCore.Proposal.estimate 16 7 23 4)))
theorem p4 : rowOK family 23 4 r4 = true := by decide +kernel
def r5 : Row := WarmCore.Proposal.fromList (eval% ((List.range (5+1)).map (WarmCore.Proposal.estimate 16 7 23 5)))
theorem p5 : rowOK family 23 5 r5 = true := by decide +kernel
def r6 : Row := WarmCore.Proposal.fromList (eval% ((List.range (6+1)).map (WarmCore.Proposal.estimate 16 7 23 6)))
theorem p6 : rowOK family 23 6 r6 = true := by decide +kernel
def r7 : Row := WarmCore.Proposal.fromList (eval% ((List.range (7+1)).map (WarmCore.Proposal.estimate 16 7 23 7)))
theorem p7 : rowOK family 23 7 r7 = true := by decide +kernel
def r8 : Row := WarmCore.Proposal.fromList (eval% ((List.range (8+1)).map (WarmCore.Proposal.estimate 16 7 23 8)))
theorem p8 : rowOK family 23 8 r8 = true := by decide +kernel
def r9 : Row := WarmCore.Proposal.fromList (eval% ((List.range (9+1)).map (WarmCore.Proposal.estimate 16 7 23 9)))
theorem p9 : rowOK family 23 9 r9 = true := by decide +kernel
def r10 : Row := WarmCore.Proposal.fromList (eval% ((List.range (10+1)).map (WarmCore.Proposal.estimate 16 7 23 10)))
theorem p10 : rowOK family 23 10 r10 = true := by decide +kernel
def r11 : Row := WarmCore.Proposal.fromList (eval% ((List.range (11+1)).map (WarmCore.Proposal.estimate 16 7 23 11)))
theorem p11 : rowOK family 23 11 r11 = true := by decide +kernel
def r12 : Row := WarmCore.Proposal.fromList (eval% ((List.range (12+1)).map (WarmCore.Proposal.estimate 16 7 23 12)))
theorem p12 : rowOK family 23 12 r12 = true := by decide +kernel
def r13 : Row := WarmCore.Proposal.fromList (eval% ((List.range (13+1)).map (WarmCore.Proposal.estimate 16 7 23 13)))
theorem p13 : rowOK family 23 13 r13 = true := by decide +kernel
def r14 : Row := WarmCore.Proposal.fromList (eval% ((List.range (14+1)).map (WarmCore.Proposal.estimate 16 7 23 14)))
theorem p14 : rowOK family 23 14 r14 = true := by decide +kernel
def r15 : Row := WarmCore.Proposal.fromList (eval% ((List.range (15+1)).map (WarmCore.Proposal.estimate 16 7 23 15)))
theorem p15 : rowOK family 23 15 r15 = true := by decide +kernel
def r16 : Row := WarmCore.Proposal.fromList (eval% ((List.range (16+1)).map (WarmCore.Proposal.estimate 16 7 23 16)))
theorem p16 : rowOK family 23 16 r16 = true := by decide +kernel
def r17 : Row := WarmCore.Proposal.fromList (eval% ((List.range (17+1)).map (WarmCore.Proposal.estimate 16 7 23 17)))
theorem p17 : rowOK family 23 17 r17 = true := by decide +kernel
def r18 : Row := WarmCore.Proposal.fromList (eval% ((List.range (18+1)).map (WarmCore.Proposal.estimate 16 7 23 18)))
theorem p18 : rowOK family 23 18 r18 = true := by decide +kernel
def r19 : Row := WarmCore.Proposal.fromList (eval% ((List.range (19+1)).map (WarmCore.Proposal.estimate 16 7 23 19)))
theorem p19 : rowOK family 23 19 r19 = true := by decide +kernel
def r20 : Row := WarmCore.Proposal.fromList (eval% ((List.range (20+1)).map (WarmCore.Proposal.estimate 16 7 23 20)))
theorem p20 : rowOK family 23 20 r20 = true := by decide +kernel
def r21 : Row := WarmCore.Proposal.fromList (eval% ((List.range (21+1)).map (WarmCore.Proposal.estimate 16 7 23 21)))
theorem p21 : rowOK family 23 21 r21 = true := by decide +kernel
def r22 : Row := WarmCore.Proposal.fromList (eval% ((List.range (22+1)).map (WarmCore.Proposal.estimate 16 7 23 22)))
theorem p22 : rowOK family 23 22 r22 = true := by decide +kernel
def r23 : Row := WarmCore.Proposal.fromList (eval% ((List.range (23+1)).map (WarmCore.Proposal.estimate 16 7 23 23)))
theorem p23 : rowOK family 23 23 r23 = true := by decide +kernel
def sheet : Sheet := (put 23 r23 (put 22 r22 (put 21 r21 (put 20 r20 (put 19 r19 (put 18 r18 (put 17 r17 (put 16 r16 (put 15 r15 (put 14 r14 (put 13 r13 (put 12 r12 (put 11 r11 (put 10 r10 (put 9 r9 (put 8 r8 (put 7 r7 (put 6 r6 (put 5 r5 (put 4 r4 (put 3 r3 (put 2 r2 (put 1 r1 (put 0 r0 (fun _ _ => 0)))))))))))))))))))))))))
theorem bounds : layerOK (check book16_7_0 book16_7_2) 23 sheet := by
  unfold layerOK sheet
  exact (addOK p23 (addOK p22 (addOK p21 (addOK p20 (addOK p19 (addOK p18 (addOK p17 (addOK p16 (addOK p15 (addOK p14 (addOK p13 (addOK p12 (addOK p11 (addOK p10 (addOK p9 (addOK p8 (addOK p7 (addOK p6 (addOK p5 (addOK p4 (addOK p3 (addOK p2 (addOK p1 (addOK p0 (nilOK _ _)))))))))))))))))))))))))
#print axioms bounds
